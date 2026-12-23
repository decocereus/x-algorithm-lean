import CacheProof.Story

/-!
Entries that are too short, and posts that are left out.
-/
namespace CacheProof.Example
open ForYou
open XFilters (F64)

/-- Post 1 has a weighted score of 0, the others as before. -/
def zero : Case := { roots := 498, score := fun n => if n = 1 then some (.fin 0) else some (.fin (2000 - n : Nat)) }

set_option maxRecDepth 100000 in
/-- With one post less, 499 are stored. -/
theorem short_first : first { roots := 496 } = some (false, viewer5, book 496 true) := by decide +kernel

set_option maxRecDepth 100000 in
/-- **499 posts are not used.** The later request asks Thunder, shows no ids, and computes `in_network` by the new list. -/
theorem short_later : later { roots := 496 } (book 496 true) = some (false, [(1, [], some false), (2, [], some true), (38, [], some true), (45, [], some true)]) := by decide +kernel

set_option maxRecDepth 100000 in
/-- **A post with a weighted score of 0 is not stored**, though it was selected and had the id 20. -/
theorem zero_first : first zero = some (false, viewer5, book 498 true [1]) := by decide +kernel

set_option maxRecDepth 100000 in
theorem zero_later : later zero (book 498 true [1]) = some (true, [(2, [], some false), (38, [21], some false), (45, [], some false)]) := by decide +kernel

end CacheProof.Example
