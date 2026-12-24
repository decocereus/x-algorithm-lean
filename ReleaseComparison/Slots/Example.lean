import ReleaseComparison.Slots.World
import SlotProof.Pages

/-!
**Pairs of pages.** In each pair the posts, the ads, the viewer and the request ID are the same. The text of the selector is the same in both releases too. What differs is the three declared defaults of the ad load.
The kernel runs `BlenderSelector` from its text, with `UserAdLoad::for_request` from its text, once per release. `check.py` runs the same pages in the compiled Rust of each release.

The posts are 1 to 35, all with the verdict `Safe`, unless a theorem says otherwise. The ads are 100, 101 and so on, and avoid nothing. All of these are made up. The lists are what the selector returns, and not what a screen shows.
-/
namespace ReleaseComparison.Slots
open BlenderProof.Example (page posts order left ids)
open BlenderProof.Small (I ad post)
open SlotProof.Example (twelve full)
open ReleaseComparison.Ads (dec18 dec23 Case)

/-- How many posts and ads a run has in its list. -/
def tally (r : BlenderProof.Res (List (Int × String × Int) × Nat)) : Option (Nat × Nat) := (order r).map fun l => (l.countP (·.1 = "Post"), l.countP (·.1 = "Ad"))

/-- A For You request without a subscription. -/
def viewerWith (state : Int) (id : Nat) : Case := ⟨.forYou, false, id, none, some state⟩
/-- The same request from a Premium viewer. -/
def premium (c : Case) : Case := { c with level := some "SubscriptionLevel::Premium" }
/-- The same request for a later page. -/
def later (c : Case) : Case := { c with bottom := true }

/-- Twelve ads that wish for places five apart: 1, 6, 11 and so on. `twelve` has them three apart: 1, 4, 7. -/
def wide : List I := (List.range 12).map fun i : Nat => ad (100+i) (1+5*i)

/-! ## First page, viewer state 1 -/

/-- **Two posts come back.** 35 posts and twelve ads. With the older defaults nine ads take the places after posts 1, 4, 7 and so on, and posts 27 to 35 are out. With the newer ones the first ad comes after post 5. Seven ads
are left, and posts 1 to 28 are in. -/
theorem light_page : order (run dec18 (viewerWith 1 4) (page 35 ++ twelve)) = some full ∧
    order (run dec23 (viewerWith 1 4) (page 35 ++ twelve)) = some (posts 1 5 ++ ("Ad", 100) :: posts 6 8 ++ ("Ad", 101) :: posts 9 11 ++ ("Ad", 102) :: posts 12 14 ++ ("Ad", 103) :: posts 15 17 ++
      ("Ad", 104) :: posts 18 20 ++ ("Ad", 105) :: posts 21 24 ++ ("Ad", 106) :: posts 25 28) := by decide +kernel

/-- The same in numbers: 26 posts and 9 ads, then 28 posts and 7 ads. -/
theorem light_counts : tally (run dec18 (viewerWith 1 4) (page 35 ++ twelve)) = some (26, 9) ∧ tally (run dec23 (viewerWith 1 4) (page 35 ++ twelve)) = some (28, 7) := by decide +kernel

/-- **The posts that the newer defaults add to this list are 27 and 28**, and none goes. -/
theorem light_difference : let before := (ids (run dec18 (viewerWith 1 4) (page 35 ++ twelve))).getD []; let after := (ids (run dec23 (viewerWith 1 4) (page 35 ++ twelve))).getD []
    after.filter (fun p => !before.contains p) = [27, 28] ∧ before.filter (fun p => !after.contains p) = [] := by decide +kernel

/-! ### Controls: the same request with one thing changed -/

/-- **A Premium viewer gets the same list in both releases.** Posts, ads, state and request ID are those of `light_page`. That the ad server would send the same ads to this viewer is part of the example and not known of X. -/
theorem premium_page : order (run dec18 (premium (viewerWith 1 4)) (page 35 ++ twelve)) = some full ∧ order (run dec23 (premium (viewerWith 1 4)) (page 35 ++ twelve)) = some full := by decide +kernel
/-- **So does a later page**, that is a bottom request. -/
theorem later_page : order (run dec18 (later (viewerWith 1 4)) (page 35 ++ twelve)) = some full ∧ order (run dec23 (later (viewerWith 1 4)) (page 35 ++ twelve)) = some full := by decide +kernel
/-- **So do a viewer with state 0 and one without a state.** -/
theorem new_viewer : order (run dec23 (viewerWith 0 4) (page 35 ++ twelve)) = some full ∧ order (run dec23 { viewerWith 1 4 with state := none } (page 35 ++ twelve)) = some full := by decide +kernel

/-! ### Fewer ads or fewer posts -/

/-- **In this state 1 example with one ad, no post comes back.** The ad moves from after post 1 to after post 5. Post 35 is out both times. -/
theorem one_ad : order (run dec18 (viewerWith 1 4) (page 35 ++ [ad 100 1])) = some (posts 1 1 ++ ("Ad", 100) :: posts 2 34) ∧
    order (run dec23 (viewerWith 1 4) (page 35 ++ [ad 100 1])) = some (posts 1 5 ++ ("Ad", 100) :: posts 6 34) := by decide +kernel

/-- **With eight ads on offer all eight are placed in both releases**, and 27 posts stay. So at the newer defaults twelve offered ads give fewer placed ads than eight do: the places are planned for nine ads,
which leaves room for 26 posts, and between post 5 and post 26 there are only seven places. -/
theorem eight_ads : tally (run dec18 (viewerWith 1 4) (page 35 ++ twelve.take 8)) = some (27, 8) ∧
    order (run dec23 (viewerWith 1 4) (page 35 ++ twelve.take 8)) = some (posts 1 5 ++ ("Ad", 100) :: posts 6 8 ++ ("Ad", 101) :: posts 9 11 ++ ("Ad", 102) :: posts 12 14 ++ ("Ad", 103) :: posts 15 17 ++
      ("Ad", 104) :: posts 18 20 ++ ("Ad", 105) :: posts 21 23 ++ ("Ad", 106) :: posts 24 26 ++ ("Ad", 107) :: posts 27 27) := by decide +kernel

/-- **On a page of 26 posts none is lost in either release.** There are nine ads, and then seven. -/
theorem short_page : tally (run dec18 (viewerWith 1 4) (page 26 ++ twelve)) = some (26, 9) ∧ tally (run dec23 (viewerWith 1 4) (page 26 ++ twelve)) = some (26, 7) := by decide +kernel

/-! ## Viewer state 6

Here the newer defaults keep each planned place with the rate 0.86, by a hash of the request ID, and use three posts as the minimum gap, regardless of the requested positions. For request 4 the hash drops the places 1 and 6, counted from 0.
For request 15 it drops none. -/

/-- The list of request 4 at the newer defaults: seven ads and 28 posts. -/
def thinned : List (String × Int) := posts 1 1 ++ ("Ad", 100) :: posts 2 7 ++ ("Ad", 101) :: posts 8 10 ++ ("Ad", 102) :: posts 11 13 ++ ("Ad", 103) :: posts 14 16 ++ ("Ad", 104) :: posts 17 22 ++
  ("Ad", 105) :: posts 23 25 ++ ("Ad", 106) :: posts 26 28
/-- The list of `wide` at the older defaults: six ads and 29 posts. -/
def spread : List (String × Int) := posts 1 1 ++ ("Ad", 100) :: posts 2 6 ++ ("Ad", 101) :: posts 7 11 ++ ("Ad", 102) :: posts 12 16 ++ ("Ad", 103) :: posts 17 21 ++ ("Ad", 104) :: posts 22 27 ++ ("Ad", 105) :: posts 28 29

/-- Which of the nine places the hash drops: those with a hash of 0.86 or more. -/
theorem dropped : let drops := fun id => (List.range 9).filter fun k => decide (LoadProof.percent (shared (viewerWith 6 id)) 86 ≤ unitHash id k)
    drops 4 = [1, 6] ∧ drops 15 = [] := by decide +kernel

/-- **Fewer ads if they ask for places three apart**: nine ads and 26 posts, then seven and 28. -/
theorem heavy_fewer : order (run dec18 (viewerWith 6 4) (page 35 ++ twelve)) = some full ∧ order (run dec23 (viewerWith 6 4) (page 35 ++ twelve)) = some thinned := by decide +kernel
/-- **More ads if they ask for places five apart**, for the same viewer, posts and request ID: six ads and 29 posts, then seven and 28. Post 29 goes. -/
theorem heavy_more : order (run dec18 (viewerWith 6 4) (page 35 ++ wide)) = some spread ∧ order (run dec23 (viewerWith 6 4) (page 35 ++ wide)) = some thinned := by decide +kernel

/-- **With another request ID the first pair has no difference**, though the keep rate is 0.86. -/
theorem heavy_same : order (run dec18 (viewerWith 6 15) (page 35 ++ twelve)) = some full ∧ order (run dec23 (viewerWith 6 15) (page 35 ++ twelve)) = some full := by decide +kernel
/-- **And the second has a larger one**: from six ads and 29 posts to nine ads and 26 posts. -/
theorem heavy_most : order (run dec18 (viewerWith 6 15) (page 35 ++ wide)) = some spread ∧ order (run dec23 (viewerWith 6 15) (page 35 ++ wide)) = some full := by decide +kernel

/-- **For a Premium viewer with state 6 both kinds of ads give the older list.** -/
theorem heavy_premium : order (run dec23 (premium (viewerWith 6 4)) (page 35 ++ twelve)) = some full ∧ order (run dec23 (premium (viewerWith 6 4)) (page 35 ++ wide)) = some spread := by decide +kernel

/-- **So the newer defaults have no single direction for state 6.** For one viewer, one request and one list of posts there are ads with which the list gets more posts, and ads with which it gets fewer. -/
theorem both_directions : ∃ ads ads' : List I,
    tally (run dec18 (viewerWith 6 4) (page 35 ++ ads)) = some (26, 9) ∧ tally (run dec23 (viewerWith 6 4) (page 35 ++ ads)) = some (28, 7) ∧
    tally (run dec18 (viewerWith 6 4) (page 35 ++ ads')) = some (29, 6) ∧ tally (run dec23 (viewerWith 6 4) (page 35 ++ ads')) = some (28, 7) := ⟨twelve, wide, by decide +kernel⟩

end ReleaseComparison.Slots
