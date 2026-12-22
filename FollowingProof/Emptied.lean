import FollowingProof.Example

/-! Added in the review: a request with a cursor whose page has no posts left, and scores that are not finite. -/
namespace FollowingProof.Example
open ForYou

/-- **The method is handed a query and comes back**, so `sent` and `done` of `following_path` can hold: with posts, after an error of Night Owl, and without the source. -/
theorem finishes : ([{ posts := some [post 30, post 20] }, { posts := none }, { adsOnly := some [5], posts := some [post 30] }] : List Setting).all (fun s =>
    ((servers s).sent .followingUrt 1 five []).isSome && match (servers s).handle 0 .followingUrt 1 five [] with | .ok _ _ => true | _ => false) = true := by decide +kernel

def cursorAt (kind : Entry.CursorType) : Entry.Cursor := ⟨9000, some 400, some kind, none⟩

/-- **A full page of which nothing is left reaches the function that makes the cursors**, for a scroll down from post 400, for a refresh from it and for a gap. Night Owl gave 101
posts, all of a blocked author. `make_urt_timeline` gets the cursor of the request, the prompt, and a page that is truncated and has no ID. -/
theorem emptied_requests : [.bottom, .top, .gap].map (fun kind => timelineAfter (cursorAt kind) { posts := some (posts 101 390), blocked := [11] }) =
    [.bottom, .top, .gap].map fun kind => [(some (cursorAt kind), [1070], pageCode ⟨true, none⟩)] := by decide +kernel

/-- **Scores that are not finite.** The infinities stay what they are. `NaN` stays `NaN`: its magnitude is above that of infinity. Rust does not fix the other bits of a `NaN`, and
these here are a choice of the model. A finite score beyond `f32` becomes infinite with its sign, so it ties with infinity. The sign of zero stays. -/
theorem nonfinite :
    let score := fun s => (followingPost (facts {}) { tweetId := 1, score := some s }).score
    score 0x7FF0000000000000 = 0x7F800000 ∧ score 0xFFF0000000000000 = 0xFF800000 ∧ score 0xFFEFFFFFFFFFFFFF = 0xFF800000 ∧ score 0x8000000000000000 = 0x80000000 ∧
      score 0x7FF8000000000000 = 0x7FC00000 ∧ (∀ s, ¬ Entry.Ordered s → s < 2 ^ 64 → Entry.infinity32 < score s % 2 ^ 31) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun s nan _ => ?_⟩
  show Entry.infinity32 < Entry.narrow s % 2 ^ 31
  unfold Entry.Ordered at nan
  unfold Entry.narrow Entry.narrowMagnitude
  split at nan <;> rename_i sign
  · rw [ite_eq_left sign, ite_eq_left (Nat.lt_of_not_le nan)]; decide +kernel
  · rw [ite_eq_right sign, ite_eq_left (Nat.lt_of_not_le nan)]; decide +kernel

end FollowingProof.Example
