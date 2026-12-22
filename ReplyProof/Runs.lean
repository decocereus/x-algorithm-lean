import ReplyProof.Example

/-! The requests of `ReplyProof.Example`, run by the kernel. -/
namespace ReplyProof.Example

/-- **The faces of the authors that replied.** Post 1 shows 20 and 30, each once. Not 40, who is blocked, and not 10, who
wrote it. Post 6 shows 20. Post 7 would too, but two posts already have faces. Post 5 has no replies. -/
theorem shown : request 5 = .posts [(1, [20, 30]), (2, []), (3, []), (4, []), (11, []), (12, []), (5, []), (6, [20]), (13, []), (7, []), (14, []), (9, [])] := by
  decide +kernel

/-- The same posts without a face. -/
def bare : Got := .posts [(1, []), (2, []), (3, []), (4, []), (11, []), (12, []), (5, []), (6, []), (13, []), (7, []), (14, []), (9, [])]

/-- **It is the viewer that counts.** 999 followers, an unknown number, or the switch as published: the same posts, no faces. -/
theorem not_shown : request 6 = bare ∧ request 4 = bare ∧ request 8 = bare := by decide +kernel

/-- **How it can go wrong.** After an error of Thunder there are no posts of it. If the call panics, so does the request. If it
never answers, neither does the request. Nobody reads the cell then. -/
theorem without_posts : request 9 = .posts [] ∧ request 10 = .panicked ∧ request 11 = .silent := by decide +kernel

/-- **Cached posts.** `ThunderSource` does not run and the cell stays empty. Post 1 comes from the cache with the user id 20 of an
earlier request. If the hydrator is on, it removes the id. If it is off, the id stays. -/
theorem cached_posts : request 7 = .posts [(1, [])] ∧ request 12 = .posts [(1, [20])] := by decide +kernel

end ReplyProof.Example
