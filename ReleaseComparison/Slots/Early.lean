import ReleaseComparison.Slots.Pages
import ReleaseComparison.Slots.First

/-!
**Viewer states 1 to 5 on a request that is not a bottom request, at the newer defaults, for every page.** `first_slot` is 4 there. So the first ad has at least five posts before it, there are at most eight ads, and at least 27 posts stay if
the page had as many. At the older defaults the first ad can come after one post and there can be nine (`light_page`).
-/
namespace ReleaseComparison.Slots
open ServerProof (FeedItem Query)
open BlenderProof (Val Reads Selected runSelector published postsOf known)
open SlotProof (Shown shownOf adsOf)
open LoadProof (Linked Page)
open ReleaseComparison.Ads
variable {X : Type} {R : Reads X} {q : Query X} {fs : List (String × Val X)} {c : Case} {cs : List (FeedItem X)} {place key : X → Int} {plan : Nat → List (Nat × ForYou.Entry.Frame)}

/-- A request from a viewer with state 1 to 5 for which the newer defaults delay the first ad. -/
structure Delayed (c : Case) : Prop where
  type : c.type = .forYou
  premium : c.premium = false
  bottom : c.bottom = false
  state : ∃ u, c.state = some u ∧ 1 ≤ u ∧ u ≤ 5

theorem first_is (R : Reads X) (D : Delayed c) : (c.load R).first = 4 := by
  obtain ⟨u, s, k⟩ := D.state
  rw [c.load_some R D.type D.premium s]
  exact congrArg Setting.first (setting_first D.bottom k)

section
variable (D : Delayed c) (C : Configured dec23 R q fs) (S : Shows R q fs c) (L : Linked R q) (G : Page R cs place key plan) (kinds : ∀ i ∈ cs, ∀ x, i.item = .other x → R.kind x ∈ known) {n : Nat} {r : Selected X}
  (ran : runSelector published R (n+260) q cs = .ok r)
include D C S L G kinds ran

/-- **Every ad in the list has at least five posts before it.** -/
theorem five_before {a z : List (Shown X)} {x : X} (e : r.items.filterMap (shownOf R) = a ++ .ad x :: z) : 5 ≤ (a.filterMap Shown.post?).length := by
  have h := SlotProof.First.posts_before (dec23_request C S L G kinds) ran e
  rw [first_is R D] at h; exact h

/-- **At most eight ads.** `eight_ads` has a page with eight. -/
theorem at_most_eight : (adsOf R r.items).length ≤ 8 := by
  by_cases h : adsOf R r.items = []
  · rw [h]; exact Nat.zero_le 8
  · have := SlotProof.First.ads_after (dec23_request C S L G kinds) ran h
    rw [first_is R D] at this; omega

/-- **27 posts stay, or all if the page has fewer.** This holds for a page of any length. In `eight_ads` it is exactly 27. -/
theorem most_stay : min (postsOf cs).length 27 ≤ (postsOf r.items).length := by
  have few := at_most_eight D C S L G kinds ran
  have h := SlotSpread.posts_shown (dec23_request C S L G kinds) ran
  split at h <;> omega
end

/-- The requests of `light_page` are of this kind, and so the assumption can be met. -/
theorem delayed_example (id : Nat) : Delayed ⟨.forYou, false, id, none, some 1⟩ := ⟨rfl, by simp [Case.premium], rfl, 1, rfl, by decide, by decide⟩

end ReleaseComparison.Slots
