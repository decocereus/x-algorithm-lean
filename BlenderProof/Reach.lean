import BlenderProof.Example

/-!
**What an ad costs in a page that For You can have.** `PhoenixCandidatePipeline` ends its list at `RESULT_SIZE`, 35 posts, so the blender gets no more
than that. All runs are by the kernel, and `checks/BlenderPath.py` repeats each one in the compiled Rust with no switch set.
-/
namespace BlenderProof.Example
open Small

/-- The posts `1` to `n`, in the order of their rank. `verdict` is the brand-safety verdict of each. -/
def page (n : Nat) (verdict : Nat → Int := fun _ => 1) : List I := (List.range n).map fun i => post (i+1) (verdict (i+1))
/-- The posts `a` to `b` as the feed shows them. -/
def posts (a b : Nat) : List (String × Int) := (List.range' a (b + 1 - a)).map fun i : Nat => ("Post", (i : Int))

/-- **One ad costs the last of 35 posts its place.** Without the ad all 35 are there. With it the feed ends at 35 items, and post 35 is out. -/
theorem last_post : order (run published {} (page 35)) = some (posts 1 35) ∧ left (run published {} (page 35)) = some 0 ∧
    order (run published {} (page 35 ++ [ad 100 1])) = some (posts 1 1 ++ ("Ad", 100) :: posts 2 34) ∧ left (run published {} (page 35 ++ [ad 100 1])) = some 1 := by decide +kernel

/-- **Two changes from one ad.** Post 2 has the verdict `HighRisk`. The ad may not stand next to it, so post 3 moves up. Post 35 is out. -/
theorem moved_and_lost : let risky := fun i => if i = 2 then 4 else 1
    order (run published {} (page 35 risky)) = some (posts 1 35) ∧
    order (run published {} (page 35 risky ++ [ad 100 1])) = some (posts 1 1 ++ ("Ad", 100) :: posts 3 3 ++ posts 2 2 ++ posts 4 34) := by decide +kernel

/-- **The post that goes need not be the last one.** Posts 2 to 34 have the verdict `MediumRisk`, so of all posts only 1 and 35 may stand next to this
ad. Post 35 changes places with post 2, and post 2 is out. A page like this is allowed by the types. How often one comes up is not known here. -/
theorem second_post : let risky := fun i => if i = 1 ∨ i = 35 then 1 else 3
    order (run published {} (page 35 risky)) = some (posts 1 35) ∧
    order (run published {} (page 35 risky ++ [ad 100 1])) = some (posts 1 1 ++ ("Ad", 100) :: posts 35 35 ++ posts 3 34) ∧
    left (run published {} (page 35 risky ++ [ad 100 1])) = some 1 := by decide +kernel

/-- **An ad that finds no place costs nothing** with the published setting: 35 posts of `HighRisk` and an ad give the 35 posts. Only the ad is left out. -/
theorem no_place : order (run published {} (page 35 (fun _ => 4) ++ [ad 100 1])) = some (posts 1 35) ∧ left (run published {} (page 35 (fun _ => 4) ++ [ad 100 1])) = some 1 := by
  decide +kernel

/-- **Up to 34 posts have room for one ad.** None is left out. Three ads cost 35 posts three places. -/
theorem room : order (run published {} (page 34 ++ [ad 100 1])) = some (posts 1 1 ++ ("Ad", 100) :: posts 2 34) ∧ left (run published {} (page 34 ++ [ad 100 1])) = some 0 ∧
    ids (run published {} (page 35 ++ [ad 100 1, ad 101 4, ad 102 7])) = some ((posts 1 32).map (·.2)) := by decide +kernel

/-- **With `safe_gap`, which is not the published setting, an ad can cost a post and not be shown.** It is put in front of post 35, the list is cut
after it, and an ad at the end is taken away. -/
theorem lost_for_nothing : order (run published { blender := "safe_gap" } (page 35 ++ [ad 100 34])) = some (posts 1 34) ∧
    left (run published { blender := "safe_gap" } (page 35 ++ [ad 100 34])) = some 2 ∧ order (run published { blender := "safe_gap" } (page 35)) = some (posts 1 35) := by decide +kernel

/-- **The cut to 35 is before the modules.** With one of each kind 40 items leave the selector, 34 of them posts. -/
theorem modules_after_cut : let r := run published {} (page 35 ++ [ad 100 1, other "Prompt" 2, other "PushToHome" 3, frame "/f" 2, other "WhoToFollow" 1, other "FeedSurvey" 5])
    (order r).map List.length = some 40 ∧ (ids r).map List.length = some 34 := by decide +kernel

/-- `true` if the evaluator does not follow the run. -/
def unfollowed (r : Res (List (Int × String × Int) × Nat)) : Bool := match r with | .error .stuck => true | _ => false
/-- **The limit of an `i32`.** The wishes of two ads are subtracted. -/
theorem too_far_apart : unfollowed (run published {} (page 6 ++ [ad 100 (-1), ad 101 2147483647])) = true ∧
    order (run published {} (page 6 ++ [ad 100 0, ad 101 2147483647])) = some (posts 1 1 ++ ("Ad", 100) :: posts 2 6) := by decide +kernel

end BlenderProof.Example
