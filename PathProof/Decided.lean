import PathProof.Example

/-! The requests of `PathProof.Example`, run by the kernel. -/
namespace PathProof.Example
open Bridge (Rs)
open ServerProof HandlerProof WiringProof RouteProof
open ForYou

/-- **A whole request.** Post 2 is missing: Phoenix got the query with `served_ids = [2]`, which a component of For You
wrote. The two posts of Phoenix come first, then the carousel, then the prompt. -/
theorem whole_request : request 5 = .items [(0, .post 101), (0, .post 103), (0, .other 109), (7, .other 70)] := by decide +kernel

/-- A test user gets an empty feed, and viewer 0 is refused. -/
theorem others : request 123 = .items [] ∧ request 0 = .refused := by decide +kernel

/-- An ads-only feed for viewer 5 has nothing of Phoenix. Viewer 6 still has. -/
theorem ads_only : request 5 (s := site (some [5])) = .items [(7, .other 70)] ∧
    request 6 (s := site (some [5])) = .items [(0, .post 101), (0, .post 103), (0, .other 109), (7, .other 70)] := by decide +kernel

end PathProof.Example
