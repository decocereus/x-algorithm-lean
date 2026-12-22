import FollowingProof.Example

/-! The requests of `FollowingProof.Example`, run by the kernel. `pageCode` writes a page as a number. -/
namespace FollowingProof.Example
open ForYou

/-- **An ordinary page.** The two posts come first and in the order of the inner pipeline, then the item of the last source. The page has the lower ID. The
returned query has the `served_ids` that a hydrator wrote. It makes no difference whether the sources finish from first to last or from last to first. -/
theorem two_posts : request { posts := some [post 30, post 20] } = .found [30, 20, 1070] (some (pageCode ⟨false, some 20⟩)) [2] ∧
    request { posts := some [post 30, post 20], reversed := true } = .found [30, 20, 1070] (some (pageCode ⟨false, some 20⟩)) [2] := by decide +kernel

/-- **The inner pipeline gets the hydrated query.** Before the hydrators the viewer follows nobody. The post of account 12 is there exactly if the hydrator found
account 12. -/
theorem hydrated_query : request { follows := some [12], posts := some [post 30, post 20 12] } = .found [20, 1070] (some (pageCode ⟨false, some 20⟩)) [2] ∧
    request { follows := some [11], posts := some [post 30, post 20 12] } = .found [30, 1070] (some (pageCode ⟨false, some 30⟩)) [2] := by decide +kernel

/-- **The limit.** 101 fetched posts are a full page, and 100 are not, however many of them are left. Here a filter leaves the two newest. -/
theorem full_page : request { posts := some (post 300 :: post 299 :: posts 99 200 12), blocked := [12] } = .found [300, 299, 1070] (some (pageCode ⟨true, some 299⟩)) [2] ∧
    request { posts := some (post 300 :: post 299 :: posts 98 200 12), blocked := [12] } = .found [300, 299, 1070] (some (pageCode ⟨false, some 299⟩)) [2] := by decide +kernel

/-- **The ID is that of the last post that is left**, not of the last one that was fetched. Here a filter dropped post 20. -/
theorem kept_id : request { posts := some [post 30, post 20 12], blocked := [12] } = .found [30, 1070] (some (pageCode ⟨false, some 30⟩)) [2] := by decide +kernel

/-- **A full page that the filters empty** is truncated and has no ID. -/
theorem emptied_page : request { posts := some (posts 101 200), blocked := [11] } = .found [1070] (some (pageCode ⟨true, none⟩)) [2] := by decide +kernel

/-- **An error of Night Owl looks like the end of the list**: the page is written, and it is the default one. An empty answer gives the same. -/
theorem error_page : request { posts := none } = .found [1070] (some (pageCode {})) [2] ∧ request { posts := some [] } = .found [1070] (some (pageCode {})) [2] := by
  decide +kernel

/-- ID 0 is never the ID of a page, but the post is shown. -/
theorem zero_id : request { posts := some [post 30, post 0] } = .found [30, 0, 1070] (some (pageCode ⟨false, some 30⟩)) [2] := by decide +kernel

/-- A `OnceLock` keeps its first value. -/
theorem first_write (a : Nat) (p p' : Entry.Pagination) : pageAt a [cellSet (Q := Unit) (C := Unit) (K := Unit) a p, cellSet a p'] = some p := by
  simp [pageAt, writesOf, asWrite_set]

/-- **From `f64` to `f32`.** 0.1 is rounded. The number after 1 becomes 1, so two scores may become equal. A score above the range of `f32` becomes infinite. No score
becomes 0, and no verdict becomes 3. -/
theorem converted_scores :
    let score := fun s : Option Nat => (followingPost (facts {}) { tweetId := 1, score := s }).score
    score (some 0x3FB999999999999A) = 0x3DCCCCCD ∧ score (some 0x3FF0000000000001) = 0x3F800000 ∧ score (some 0x3FF0000000000000) = 0x3F800000 ∧
      score (some 0x7FEFFFFFFFFFFFFF) = 0x7F800000 ∧ score none = 0 ∧ (followingPost (facts {}) { tweetId := 1 }).brandSafetyVerdict = 3 := by decide +kernel

end FollowingProof.Example
