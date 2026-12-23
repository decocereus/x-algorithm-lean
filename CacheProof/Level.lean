import CacheProof.Default
import CacheProof.Short
import TimelineRules

/-!
What an old `in_network` decides.

`VFCandidateHydrator` runs after the selection, also in a request that uses the cache. Its text asks the visibility service about a post under `TimelineHome` if
`in_network` is `Some(true)`, and under the longer list `TimelineHomeRecommendations` otherwise. `TimelineRules` has what this text asks for. Here the field is
the one that an earlier request left on a cached post.
-/
namespace CacheProof
open TimelineProof (Cand homeAsks otherAsks)
variable {C X : Type}

/-- The text of its `enable`, which is the default of the trait, says yes on a request that uses the cache. -/
theorem level_on : RouteProof.decided (RouteProof.knowing [(flagName, true)] []) Activation.Component.VFCandidateHydrator = some true := by decide +kernel

/-- **The old list picks the visibility rules.** `cs` are the posts that `VFCandidateHydrator` gets, `row` is what its text reads of one, and `net` is `in_network`. `c` has
the `in_network` that the list of an earlier request `q` gave to the post `o` (`mark_from`). If that viewer followed the author then, the text asks about `c` at
`TimelineHome`. If not, it asks at `TimelineHomeRecommendations`, and not at `TimelineHome` unless another post brings in the same id. -/
theorem level_of_mark {V : View C} {q : Asked} {o : C} {net : X → Option Bool} {row : X → Cand} (reads : ∀ c, (row c).inNetwork = net c) {cs : List X} {c : X} (m : c ∈ cs)
    (mark : net c = some (follows V q o)) :
    (follows V q o = true → (row c).id ∈ homeAsks (cs.map row)) ∧
    (follows V q o = false → (row c).id ∈ otherAsks (cs.map row) ∧
      ((∀ d ∈ cs, (row d).retweeted ≠ some (row c).id ∧ ((row d).id = (row c).id → net d = net c)) → (row c).id ∉ homeAsks (cs.map row))) := by
  have mr : row c ∈ cs.map row := List.mem_map_of_mem m
  refine ⟨fun f => (TimelineRules.for_you_home _ _).mpr ⟨_, mr, .inl ⟨by rw [reads, mark, f], rfl⟩⟩, fun f => ⟨(TimelineRules.for_you_recommendations _ _).mpr
    ⟨_, mr, .inl ⟨by rw [reads, mark, f]; simp, rfl⟩⟩, fun alone h => ?_⟩⟩
  obtain ⟨e, me, h⟩ := (TimelineRules.for_you_home _ _).mp h
  obtain ⟨d, md, rfl⟩ := List.mem_map.mp me
  obtain ⟨a, b⟩ := alone d md
  rcases h with ⟨n, e⟩ | e
  · rw [reads, b e.symm, mark, f] at n; cases n
  · exact a e

namespace Example

/-- What `VFCandidateHydrator` reads of a post in the examples, which quote and repost nothing. -/
def rowOf (p : Nat × List Nat × Option Bool) : Cand := { id := p.1, inNetwork := p.2.2 }

/-- `usual` with one post less. `short_first` and `short_later` have the switch on, which is hypothetical. -/
def shortUsual : Case := { usual with roots := 496 }

set_option maxRecDepth 100000 in
/-- The first request stores 499 posts, without ids. -/
theorem short_usual_first : first shortUsual = some (false, viewer5, book 496 false) := by decide +kernel

set_option maxRecDepth 100000 in
/-- **499 posts are not used at the published defaults either.** The posts and fields are those of `short_later`. -/
theorem short_usual_later : later shortUsual (book 496 false) = some (false, [(1, [], some false), (2, [], some true), (38, [], some true), (45, [], some true)]) := by decide +kernel

set_option maxRecDepth 100000 in
/-- **The later request of `usual_later` when the `GET` finds nothing.** The case, the query and the lists are the same. Only the entry is missing. -/
theorem usual_gone : later usual [] = some (false, [(1, [], some false), (2, [], some true), (38, [], some true), (45, [], some true)]) := by decide +kernel

/-- **The posts of `usual_later`, `usual_gone` and `short_usual_later`**, all at the published default of the switch. With the cache, post 1 is asked for at `TimelineHome` and
the others at `TimelineHomeRecommendations`. By the list that the same viewer has now it is the other way round, and so it is without an entry or with one that is too short. -/
theorem levels : ∃ cached fresh, later usual (book 497 false) = some (true, cached) ∧ later usual [] = some (false, fresh) ∧ later shortUsual (book 496 false) = some (false, fresh) ∧
    (homeAsks (cached.map rowOf), otherAsks (cached.map rowOf)) = ([1], [2, 38, 45]) ∧
    (homeAsks (fresh.map rowOf), otherAsks (fresh.map rowOf)) = ([2, 38, 45], [1]) :=
  ⟨_, _, usual_later, usual_gone, short_usual_later, by decide +kernel, by decide +kernel⟩

end Example
end CacheProof
