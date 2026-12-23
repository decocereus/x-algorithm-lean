import FeedLimitProof.Witness

/-!
The long feed, seen from the general theorem.
-/
namespace FeedLimit.Example
open ServerProof (Query FeedItem tweets feedMessage respondV)
open WiringProof PathProof OuterComposition.Example
open SharedTimeline (liveLinked)
open ForYou

/-- The items that a plain method shows are those of the feed that it sends. -/
theorem items_in (header : Z) (f : ServerProof.Feed Z) : itemsIn (.ok (respondV header (feedMessage f))) = some (f.items.map shown) := by
  show some (((ServerProof.asItems (ServerProof.itemsV f.items)).getD []).map shown) = _
  rw [ServerProof.asItems_enc]; rfl

/-- **`FOR_YOU_MAX_RESULT_SIZE` holds for the pipeline and not for the feed.** This server meets every assumption of `request_limits`. The request finishes, and in this one request the pipeline selected 48 items, 35 of them
posts, while the server answered with 84: it added a row for each post and one trace frame. -/
theorem over_the_limit : ∃ v outs t q f h r, ask full .debug cards = .ok (v, outs) t ∧ v = .ok (respondV (Method.debug.header (liveLinked U (hooded full)).server caller) (feedMessage f)) ∧
    Limits U (hooded full) h q f r 35 1 ∧ r.selected.length = 48 ∧ (tweets f.items).length = 35 ∧ f.items.length = 84 := by
  have e := longest
  unfold feedOf at e
  split at e
  · next v outs t done =>
    obtain ⟨d, T, J, z⟩ := met full
    rcases request_limits U (fun _ => noReplies) (hooded full) d T J z .debug 0 caller (some { viewerId := 5 }) cards done with ⟨err, rfl, -⟩ | ⟨p, q₀, f, t₀, t₁, -, -, -, who, shows⟩
    · cases e
    · have shows : v = _ := shows
      rw [shows, items_in] at e
      have long : f.items.length = 84 := by
        have := congrArg (Option.map (·.1)) e
        simpa [sizes] using this
      rcases who with ⟨-, rfl⟩ | ⟨user, r, rows, frames, L⟩
      · cases long
      · have a := L.sized.length
        have b := L.sized.rows_posts
        have c := L.sized.frames_one
        have p := L.posts
        have k := L.pipeline
        change _ = r.selected.length + _ + _ at a
        change _ ≤ (tweets r.selected).length at b
        have x : rows = 35 := by omega
        have y : frames = 1 := by omega
        subst x y
        exact ⟨v, outs, t, _, f, _, r, done, shows, L, by omega, by rw [L.same]; omega, long⟩
  · cases e

end FeedLimit.Example
