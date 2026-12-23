import OuterCompositionProof.Stages

/-!
Phoenix's full 35 posts, where an ad and the post that it went for can both be missing.
-/
namespace OuterComposition.Example

/-- The ad 101 is by the author of post 35. The ad 100 is by nobody in the feed. -/
def gone : Int × Int × Int := (101, 1035, 4)
def other : Int × Int × Int := (100, 900, 1)

/-- Is the ad 101 filtered out, how many posts are left, is post 35 among them, how many items did the selector leave out, and how many items are there before the cut? -/
def fate (ads : List (Int × Int × Int)) (prompts : Nat) : Option (Bool × Nat × Bool × Nat × Nat) :=
  (stages { posts := 35, ads, prompts } (asked none)).map fun r => (r.filtered.contains ("Item::Ad", 101), ((posts (some r)).getD []).length, r.has "Item::Post" 35, r.left, r.whole.length)

/-- **The selector's own limit takes post 35, after its author's ad went for it.** With another ad in the feed, `BlenderSelector` keeps 35 posts and ads together. So neither the ad nor the post is there. -/
theorem lost_to_an_ad : fate [gone, other] 1 = some (true, 34, false, 1, 36) := by decide +kernel

/-- **If that was the only ad, the blender has no ads and all 35 posts stay.** -/
theorem stays : fate [gone] 1 = some (true, 35, true, 0, 36) := by decide +kernel

/-- **The cut at 48 takes the post only when at least 14 other items are there.** With 13 prompts there are 48 items. With 14 the last post is the 49th. -/
theorem lost_to_the_cut : fate [gone] 13 = some (true, 35, true, 0, 48) ∧ fate [gone] 14 = some (true, 34, false, 0, 49) := by decide +kernel

end OuterComposition.Example
