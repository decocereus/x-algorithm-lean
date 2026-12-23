import BlenderProof.Small
import BlenderProof.Insertions

/-!
Requests that the kernel runs through the text of the selector, for the published settings and the others.
-/
namespace BlenderProof.Example
open Small ServerProof

/-- Nine posts, three ads and one of each module. Posts 3, 6, 7 and 8 have brand-safety verdicts other than safe. -/
def feed : List I := [post 1, post 2, post 3 4, post 4, post 5, post 6 2, post 7 3, post 8 3, post 9, ad 100 1, ad 101 4 "BsrHigh", ad 102 7 "BsrLow", other "WhoToFollow" 1,
  other "Prompt" 2, other "PushToHome" 3, frame "/f" 2, other "FeedSurvey" 5, other "VideoCarousel" 6]

/-- The feed of a run, and how many posts and ads the selector leaves out. -/
def shown (r : Res (List (Int × String × Int) × Nat)) : Option (List (Int × String × Int) × Nat) := match r with | .ok r => some r | .error _ => none
/-- Kinds and IDs of a run, in the order of the feed. -/
def order (r : Res (List (Int × String × Int) × Nat)) : Option (List (String × Int)) := match r with | .ok r => some (r.1.map (·.2)) | .error _ => none
/-- IDs of the posts, in the order of the feed. -/
def ids (r : Res (List (Int × String × Int) × Nat)) : Option (List Int) := match r with
  | .ok r => some (r.1.filterMap fun x => if x.2.1 = "Post" then some x.2.2 else none) | .error _ => none
/-- What the selector leaves out: how many posts and ads. -/
def left (r : Res (List (Int × String × Int) × Nat)) : Option Nat := match r with | .ok r => some r.2 | .error _ => none
/-- `true` if the evaluator refuses the run because it makes a post. -/
def forges (r : Res (List (Int × String × Int) × Nat)) : Bool := match r with | .error .forged => true | _ => false

/-- **The published setting, with everything.** `position` is not the place in the feed: three items say 0, the second post says 2 and is at
place 5, and Who to Follow says 6 at place 7. The carousel is gone, since there is Who to Follow. -/
theorem slot_spread : shown (run published {} feed) = some ([(0, "PushToHome", 3), (0, "Prompt", 2), (2, "/f", 2), (0, "Post", 1), (1, "Ad", 100), (2, "Post", 2), (3, "Post", 3),
    (6, "WhoToFollow", 1), (4, "Post", 4), (5, "Ad", 101), (6, "Post", 5), (12, "FeedSurvey", 5), (7, "Post", 6), (8, "Post", 7), (9, "Post", 8), (10, "Post", 9)], 1) := by
  decide +kernel

/-- **An ad can move posts, also with the published setting.** Post 2 has the verdict `HighRisk`, and an ad wishes for the place after post 1. The ad
may not stand next to post 2, so post 3 moves up and post 2 comes after it. With `safe_gap` the ad moves instead. -/
theorem order_with_ad : let page := [post 1, post 2 4, post 3, post 4, post 5, post 6, ad 100 1]
    order (run published {} page) = some [("Post", 1), ("Ad", 100), ("Post", 3), ("Post", 2), ("Post", 4), ("Post", 5), ("Post", 6)] ∧
    order (run published { blender := "safe_gap" } page) = some [("Post", 1), ("Post", 2), ("Post", 3), ("Ad", 100), ("Post", 4), ("Post", 5), ("Post", 6)] := by decide +kernel

/-! The other settings, for the nine posts of `slot_spread`. Four of the six move some. `slot_spread` and `safe_gap` do not here. -/
theorem safe_gap_order : ids (run published { blender := "safe_gap" } feed) = some [1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide +kernel
theorem partition_order : ids (run published { blender := "partition_organic_low_risk" } feed) = some [1, 2, 4, 9, 5, 6, 3, 7, 8] := by decide +kernel
/-- A setting that the selector does not know is `partition_organic_low_risk`. -/
theorem unknown_setting_order : ids (run published { blender := "an unknown name" } feed) = some [1, 2, 4, 9, 5, 6, 3, 7, 8] := by decide +kernel
theorem multi_risk_order : ids (run published { blender := "multi_risk" } feed) = some [1, 2, 4, 5, 7, 8, 6, 9, 3] := by decide +kernel
theorem least_movement_order : ids (run published { blender := "least_movement" } feed) = some [1, 2, 3, 5, 6, 7, 4, 9, 8] := by decide +kernel
theorem time_gap_order : ids (run published { blender := "time_gap" } feed) = some [1, 2, 4, 5, 6, 9, 3, 7, 8] := by decide +kernel

/-- **A timeline for ads only** has no post and no module, in their place the ads. Nothing says that the posts and modules were left out
but the number of posts. -/
theorem ads_only : shown (run published { adsOnly := true } feed) = some ([(0, "Ad", 100), (1, "Ad", 101), (2, "Ad", 102)], 9) := by decide +kernel

/-- Fewer than five posts get no ad. The ads are left out, the posts are not. -/
theorem few_posts : shown (run published {} (feed.take 4 ++ [ad 100 1])) = some ([(0, "Post", 1), (1, "Post", 2), (2, "Post", 3), (3, "Post", 4)], 1) := by decide +kernel

/-- **An ad can cost posts.** With an ad, the blender ends the feed at 35 items. Without one, all 36 posts are there. -/
theorem all_without_ads : (ids (run published {} ((List.range 36).map fun i => post (i+1)))).map List.length = some 36 := by decide +kernel
theorem cut_with_ads : let r := run published {} ((List.range 36).map (fun i => post (i+1)) ++ [ad 100 1])
    ids r = some ((List.range 34).map fun i => ((i+1 : Nat) : Int)) ∧ left r = some 2 := by decide +kernel

/-- Without Who to Follow, the carousel has its place. The switch moves it. -/
theorem carousel_moves : let some_ := [post 1, post 2, post 3, post 4, post 5, post 6, other "VideoCarousel" 6]
    order (run published {} some_) = some [("Post", 1), ("Post", 2), ("Post", 3), ("Post", 4), ("Post", 5), ("VideoCarousel", 6), ("Post", 6)] ∧
    order (run published { carousel := 2 } some_) = some [("Post", 1), ("VideoCarousel", 6), ("Post", 2), ("Post", 3), ("Post", 4), ("Post", 5), ("Post", 6)] := by decide +kernel

/-- Of two Who to Follow modules the first is used, of two pushed posts, surveys or carousels the last. The others go nowhere. -/
theorem one_of_each : order (run published {} [post 1, other "WhoToFollow" 1, other "WhoToFollow" 2, other "PushToHome" 3, other "PushToHome" 4, other "FeedSurvey" 5, other "FeedSurvey" 6]) =
      some [("PushToHome", 4), ("Post", 1), ("WhoToFollow", 1), ("FeedSurvey", 6)] ∧
    order (run published {} [post 1, other "VideoCarousel" 1, other "VideoCarousel" 2]) = some [("Post", 1), ("VideoCarousel", 2)] := by decide +kernel

/-! ## The insertions alone -/

/-- `addAll` on a bare list, with every module. Nothing of the blended feed is lost or renumbered. -/
theorem insertions_shown : let m : Modules Nat := { prompts := [1, 2], whoToFollow := [3, 4], carousel := none, carouselPosition := 6, push := some 5, frames := [], plan := fun _ => [], survey := some 6 }
    let kind : Val Nat → Int × Nat := fun v => match v with | .struct _ [(_, .int n _), (_, .some (.con _ [.load x]))] => (n, x) | .struct _ [(_, .int n _), (_, .some (.con _ [.post p]))] => (n, p.tweetId) | _ => (-1, 0)
    (addAll m ((List.range 10).map fun i : Nat => placedAt (i : Int) "Item::Post" (.post { tweetId := 100 + i }))).map kind =
      [(0, 5), (0, 1), (0, 2), (0, 100), (1, 101), (2, 102), (6, 3), (3, 103), (4, 104), (5, 105), (6, 106), (12, 6), (7, 107), (8, 108), (9, 109)] := by decide +kernel

end BlenderProof.Example
