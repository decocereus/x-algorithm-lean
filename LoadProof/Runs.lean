import LoadProof.Example
import OuterCompositionProof.Stages

/-!
**Requests where the count shows something.** The kernel runs the texts of the sources, of `for_request`, and of the selector with its ads blender. The filters are `early` and `late`, which `OuterFilterProof` shows
to be their texts, and the last step is the cut. Phoenix's items are given.
-/
namespace LoadProof.Example
open ServerProof (Query FeedItem)
open StageProof (sourceCall)
open OuterComposition
open OuterComposition.Example (Z asked phoenix_ join shown)
open WiringProof PathProof
open BlenderProof (runSelector postsOf nat)
open SlotProof (adsOf)
open OuterFilter (early late)
open ForYou

/-- How many there are at each step. -/
structure Steps where
  /-- Posts and ads that the selector gets. -/
  came : Nat × Nat
  /-- The other items of its choice. -/
  modules : Nat
  /-- Posts and ads of its choice. -/
  chosen : Nat × Nat
  /-- Posts and ads after the third filter. -/
  kept : Nat × Nat
  /-- Posts and ads in the response. -/
  shown : Nat × Nat
  deriving DecidableEq, Repr

def steps (S : Setup) (q : Query Z) : Option Steps :=
  match ((join S.c {}).outerRun []).fetches.join ((forYou.sources.tail.filter ((OuterComposition.Example.outer S.c).on · q)).map (sourceCall q)) [] with
  | .ok rs _ =>
    let count := fun is : List (FeedItem Z) => ((postsOf is).length, (adsOf (blender S) is).length)
    let a := (early (world S).filters q (merged (some (phoenix_ S.c) :: rs))).1
    match runSelector BlenderProof.published (blender S) 400 q a with
    | .ok out => let l := (late (world S).filters q out.items).1; some ⟨count a, (modulesIn (blender S) out.items).length, count out.items, count l, count (l.take 48)⟩
    | .error _ => none
  | _ => none

/-- A later page of For You. -/
def later : Query Z := { asked none with isBottomRequest := true }

/-- **Room for nine ads.** With 26 posts nothing is lost for them. With 35 it is nine posts. The one module is a prompt. -/
theorem room : steps { c := { posts := 26, ads := twelve } } (asked none) = some ⟨(26, 12), 1, (26, 9), (26, 9), (26, 9)⟩ ∧
    steps { c := { posts := 35, ads := twelve } } (asked none) = some ⟨(35, 12), 1, (26, 9), (26, 9), (26, 9)⟩ := by decide +kernel

/-- **The cut takes one more post, and no ad.** The page starts with 35 posts and 12 ads. The selector chooses 26 posts and 9 ads and puts the 14 prompts first, 49 items. The cut takes the last one, a post. So 25 posts, 9 ads and
14 prompts are in the response: ten posts are lost against nine ads. **With 13 prompts the cut takes nothing**, so 13 modules is the exact limit here. -/
theorem cut_too : steps { c := { posts := 35, ads := twelve, prompts := 14 } } (asked none) = some ⟨(35, 12), 14, (26, 9), (26, 9), (25, 9)⟩ ∧
    steps { c := { posts := 35, ads := twelve, prompts := 13 } } (asked none) = some ⟨(35, 12), 13, (26, 9), (26, 9), (26, 9)⟩ := by decide +kernel

/-- **A post is lost for an ad that is not in the response.** `EnableAdAdjacentServedFilter` is on, which is not the published value, and all posts were served before. The selector gives up a post for the one ad. Then the
third filter takes the ad, as it may not stand next to a post that was served before. The post does not come back. With the filter off the ad stays, and so it does with the filter on if no post was served before (`late_idle`).

Phoenix's items are given here. At the declared defaults Phoenix has a filter of its own that takes out served posts (`PreviouslyServedPostsFilter`, `EnableServedFilterAllRequests` is on). So this page needs that one switched off too. -/
theorem unseen_ad : let served := (List.range 35).map (· + 1)
    steps { c := { posts := 35, ads := [(100, 900, 1)], adjacent := true } } (asked none served) = some ⟨(35, 1), 1, (34, 1), (34, 0), (34, 0)⟩ ∧
    steps { c := { posts := 35, ads := [(100, 900, 1)] } } (asked none served) = some ⟨(35, 1), 1, (34, 1), (34, 1), (34, 1)⟩ ∧
    steps { c := { posts := 35, ads := [(100, 900, 1)], adjacent := true } } (asked none [99]) = some ⟨(35, 1), 1, (34, 1), (34, 1), (34, 1)⟩ := by decide +kernel

/-- **A switch of the load moves the loss.** `AdsLaterKeepPct` is set to 50 for this page, which is a later page. A viewer without Premium gets fewer ads there and more posts. A Premium viewer keeps the default load. So for the
published defaults the subscription makes no difference to the load, and for others it does. `unit_hash` is made up here (`bare`), so 30 and 5 are not X's numbers. -/
theorem thinner : let half := [("AdsLaterKeepPct", nat 50)]; let c := { posts := 35, ads := twelve }
    (steps { c, sets := half } later).map (·.shown) = some (30, 5) ∧ (steps { c, sets := half, level := some "SubscriptionLevel::Premium" } later).map (·.shown) = some (26, 9) := by decide +kernel

end LoadProof.Example
