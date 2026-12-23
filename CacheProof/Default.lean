import CacheProof.Story

/-!
The published defaults: `EnableFollowingRepliedUsersFacepile` is off.
-/
namespace CacheProof.Example
open ForYou

/-- The published setting. The number of followers does not matter then. -/
def usual : Case := { faces := false }

set_option maxRecDepth 100000 in
theorem usual_first : first usual = some (false, viewer5, book 497 false) := by decide +kernel

set_option maxRecDepth 100000 in
/-- **No ids come back, but the old `in_network` does.** -/
theorem usual_later : later usual (book 497 false) = some (true, [(1, [], some true), (2, [], some false), (38, [], some false), (45, [], some false)]) := by decide +kernel

end CacheProof.Example
