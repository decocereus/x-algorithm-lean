import PathProof.Example

/-! Changes to `PathProof.Example` that show in the response. -/
namespace PathProof.Example
open Bridge (Rs)
open ServerProof HandlerProof WiringProof RouteProof
open ForYou

/-! ## Changes that show -/

/-- **If Phoenix got the query of the request**, as here, where no component of For You changes it, post 2 would be there. -/
theorem unchanged_query : let s := { site with outer := fun _ => { outer none with query := (works none (FeedItem X)).query } }
    request 5 (s := s) = .items [(0, .post 101), (0, .post 102), (0, .post 103), (0, .other 109), (7, .other 70)] := by decide +kernel

/-- **Another text of `source` gives another response**: without the carousel, and with posts at position 1. -/
theorem edited_source : request 5 Edited.postsOnly = .items [(0, .post 101), (0, .post 103), (7, .other 70)] ∧
    request 5 Edited.secondPlace = .items [(1, .post 101), (1, .post 103), (0, .other 109), (7, .other 70)] := by decide +kernel

/-- **`Sound.enable` fails for another text of `enable`**, without the negation. -/
theorem edited_enable (h : History X Built) (q : Query X) : ServerProof.run (outerWorld site.running.posts site.running.ads Src.source 5)
    Edited.adsOnlyOnly [self site.running.posts, queryV q] h ≠ .ok (.bool ((site.running.outer h).on scoredPosts q), []) [] := by
  have on : (site.running.outer h).on scoredPosts q = !(ads none).only q := by rw [Site.switched (sound none)]; rfl
  have call : deeper site.running.posts site.running.ads Src.source 5 ⟨queryV q, "is_ads_only_timeline", []⟩ = pure (.bool ((ads none).only q), []) :=
    ads_source _ _ _ q
  rw [on]
  obtain ⟨fs, r⟩ := HandlerProof.read q
  have edited : ServerProof.run (outerWorld site.running.posts site.running.ads Src.source 5) Edited.adsOnlyOnly [self site.running.posts, queryV q] =
      pure (.bool ((ads none).only q), []) := by
    unfold outerWorld
    generalize deeper site.running.posts site.running.ads Src.source 5 = f at call ⊢
    rw [r.eq] at call ⊢
    runs [Edited.adsOnlyOnly, worldOf, pureCall, HandlerProof.Servers.worldOf, HandlerProof.Servers.pureCall, HandlerProof.Servers.future,
      Services.pureCall, Services.remote, self, call]
  rw [edited]
  intro e
  injection e with e
  injection e with e
  injection e with e
  cases x : (ads none).only q <;> rw [x] at e <;> cases e

/-- **A panic in Phoenix ends the request.** Here `BlockedUserIdsQueryHydrator` panics. -/
theorem phoenix_panics : let s := { site with inner := fun _ => { inner none with query := fun k =>
      { hydrate := fun q => if k.type = "BlockedUserIdsQueryHydrator" then none else some (.ok q), update := fun q _ => q } } }
    request 5 (s := s) = .panicked := by decide +kernel

end PathProof.Example
