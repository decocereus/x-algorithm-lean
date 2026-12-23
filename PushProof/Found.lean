import PushProof.ServerExample

/-!
A finished request whose pushed post is there.
-/
namespace PushProof.Example
open BlenderProof (published)

/-- **The lookup finds post 6, and it is there once**, as a push item. So `push_from_source` speaks of something. -/
theorem found : outcome published .found (some 6) = some (with6, some 6) := by decide +kernel

end PushProof.Example
