import CacheProof.Story

/-!
The kernel runs the two requests, with the hydrator switched on. This is a hypothetical setting: the published default of the switch is off.
-/
namespace CacheProof.Example
open ForYou

/-- What the later requests show of the four posts that they pick. -/
def seen (first third : List Nat) : List (Nat × List Nat × Option Bool) := [(1, first, some true), (2, [], some false), (38, third, some false), (45, [], some false)]

set_option maxRecDepth 100000 in
/-- **The first request** has 497 root posts and 3 replies. It used no cache and stores these 500 posts. Post 1 has the id 20 and post 38 the id 21. The reply
to post 45 leaves nothing, as the selector took only the posts up to 40. -/
theorem written_first : first {} = some (false, viewer5, book 497 true) := by decide +kernel

set_option maxRecDepth 100000 in
/-- **A later request that does not run the hydrator shows both ids.** Its viewer has lost their 1000 followers. It also shows that author 10 is followed,
though the viewer follows only author 11 by now. -/
theorem read_later : later {} (book 497 true) = some (true, seen [20] [21]) := by decide +kernel

set_option maxRecDepth 100000 in
/-- **A later request that runs the hydrator shows none**, with the same entry. -/
theorem read_on : later { later := some 1000 } (book 497 true) = some (true, seen [] []) := by decide +kernel

end CacheProof.Example
