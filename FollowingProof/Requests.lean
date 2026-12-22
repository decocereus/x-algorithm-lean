import FollowingProof.Example

/-! More requests of `FollowingProof.Example`: without the source, and from the gRPC request on. They are in a file of their own so that both can be checked at once. -/
namespace FollowingProof.Example
open ForYou

/-- **Without the source there is no page**: for a viewer who follows nobody, after an error of the hydrator, and for a viewer with an ads-only timeline. Another viewer
still has posts. -/
theorem source_off : request { follows := some [], posts := some [post 30] } = .found [1070] none [2] ∧
    request { follows := none, posts := some [post 30] } = .found [1070] none [2] ∧
    request { adsOnly := some [5], posts := some [post 30] } = .found [1070] none [2] ∧
    request { adsOnly := some [5], posts := some [post 30] } (viewer := 6) = .found [30, 1070] (some (pageCode ⟨false, some 30⟩)) [2] := by decide +kernel

/-- **From the gRPC request to `make_urt_timeline`.** The third request had a page and the fourth had none, but the timeline is given the same. -/
theorem timelines : timeline { posts := some [post 30, post 20] } = [([30, 20, 1070], pageCode ⟨false, some 20⟩)] ∧
    timeline { posts := some (posts 101 200), blocked := [11] } = [([1070], pageCode ⟨true, none⟩)] ∧
    timeline { posts := none } = [([1070], pageCode {})] ∧ timeline { adsOnly := some [5], posts := some [post 30] } = [([1070], pageCode {})] := by
  decide +kernel

end FollowingProof.Example
