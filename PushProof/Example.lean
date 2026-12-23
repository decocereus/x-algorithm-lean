import PushProof.Pushes

/-!
Runs of X's text of the selector that the kernel does.
-/
namespace PushProof.Example
open BlenderProof
open Small ServerProof

/-- **None in, none out**, with each ads blender and for ads only. These runs end. -/
theorem none_made : (∀ b ∈ blenders, pushes published { blender := b } bare = some []) ∧ pushes published { adsOnly := true } bare = some [] := by decide +kernel

/-- **One in, the same one out**, with each ads blender. A timeline with ads only drops it. -/
theorem one_kept : (∀ b ∈ blenders, pushes published { blender := b } (bare ++ [other "PushToHome" 3]) = some [("PushToHome", 3)]) ∧
    pushes published { adsOnly := true } (bare ++ [other "PushToHome" 3]) = some [] := by decide +kernel

/-- **Of two the last stays.** So a push item that came in can be missing, and the theorems do not say otherwise. -/
theorem last_kept : pushes published {} (other "PushToHome" 3 :: bare ++ [other "PushToHome" 4]) = some [("PushToHome", 4)] := by decide +kernel

/-- Only a push item comes in, and it is the feed. -/
theorem alone : pushes published {} [other "PushToHome" 3] = some [("PushToHome", 3)] ∧ pushes published {} [] = some [] := by decide +kernel

end PushProof.Example
