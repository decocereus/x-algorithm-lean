import ReleaseComparison.Slots.World
import SlotSpread

/-!
**Every page, not only the examples.** What `SlotSpread` proves of a fair load holds at the newer defaults, with the load that `for_request` gives there. And a request whose load did not change gets the same list in both releases.
-/
namespace ReleaseComparison.Slots
open Bridge (Rs)
open ServerProof (FeedItem Query)
open BlenderProof (Val Reads Selected Texts runSelector published postsOf known)
open BlenderProof.Small (Thing I)
open SlotProof (Load Request adsOf defaultLoad framesOf)
open LoadProof (loadOf adsOnlyOf withLoad Linked Page names_are)
open ReleaseComparison.Ads
variable {X : Type} {R : Reads X} {q : Query X} {fs : List (String × Val X)} {c : Case} {cs : List (FeedItem X)} {place key : X → Int} {plan : Nat → List (Nat × ForYou.Entry.Frame)}

/-! ## The newer loads are fair -/

theorem setting_shape (b : Bool) (u : Int) : (∀ g, (settingOf b u).spacing = some g → g = 3) ∧ (settingOf b u).first ≤ 4 := by
  by_cases h : u = 6 ∨ u = 7
  · rw [setting_heavy b h]
    exact ⟨fun g e => (Option.some.inj (show (some 3 : Option Nat) = some g from e)).symm, Nat.zero_le 4⟩
  · by_cases k : b = false ∧ 1 ≤ u ∧ u ≤ 5
    · rw [setting_first k.1 k.2]
      exact ⟨fun g e => (by have e : (none : Option Nat) = some g := e; cases e), Nat.le_refl 4⟩
    · rw [setting_rest h k]
      exact ⟨fun g e => (by have e : (none : Option Nat) = some g := e; cases e), Nat.zero_le 4⟩

/-- **The loads of the newer defaults**: no even spread, a spacing of 3 if there is one, and a first slot of at most 4. -/
theorem load_shape (R : Reads X) (c : Case) : (c.load R).even = false ∧ (∀ g, (c.load R).spacing = some g → g = 3) ∧ (c.load R).first ≤ 4 := by
  by_cases y : c.type = .forYou ∧ c.premium = false
  · cases s : c.state with
    | none =>
      rw [c.load_none R y.1 y.2 s]
      exact ⟨rfl, fun g e => (by have e : (none : Option Nat) = some g := e; cases e), Nat.zero_le 4⟩
    | some u =>
      rw [c.load_some R y.1 y.2 s]
      exact ⟨rfl, setting_shape c.bottom u⟩
  · rw [c.load_other R y]
    exact ⟨rfl, fun g e => (by have e : (none : Option Nat) = some g := e; cases e), Nat.zero_le 4⟩

theorem not_ads_only (C : Configured dec23 R q fs) : adsOnlyOf R q = .ok (.bool false) := by
  obtain ⟨n, h⟩ := C.viewer.user
  exact LoadProof.ads_only_runs (on := false) (ids := []) (user := n) C.viewer.params (C.at23 "EnableAdsOnlyTimeline" rfl) (C.at23 "AdsOnlyTimelineViewerIds" rfl) h

/-- **The request that `SlotSpread` is about, at the defaults of 2026-12-23.** Nothing is assumed of the load: it is `c.load R`, by `dec23_load`. `LoadProof.published_request` is the same for the older defaults. `Linked` says that the
selector gets what the texts of `for_request` and `is_ads_only_timeline` answer, and `Page` that the fields of posts and ads have values of their types. -/
theorem dec23_request (C : Configured dec23 R q fs) (S : Shows R q fs c) (L : Linked R q) (G : Page R cs place key plan) (kinds : ∀ i ∈ cs, ∀ x, i.item = .other x → R.kind x ∈ known) : Request R q cs place key (c.load R) 6 plan where
  world :=
    { switches := ⟨3, fs, ⟨C.viewer.params, by have h := L.adsOnly; rw [not_ads_only C] at h; exact (Except.ok.inj h).symm, C.at23 "AdsBlenderType" rfl, false, C.at23 "AdsTimeGapMinOrganicGap" rfl⟩, C.at23 "VideoCarouselPosition" rfl⟩
      small := by decide
      planned := G.planned
      fits := G.fits }
  known := kinds
  load := by have h := L.load; rw [dec23_load C S] at h; exact (Except.ok.inj h).symm
  fair :=
    { typed := G.typed
      hash := G.hash
      near := G.near
      even := (load_shape R c).1
      gap := fun g e => by have := (load_shape R c).2.1 g e; omega
      first := by have := (load_shape R c).2.2; omega
      posts := Nat.lt_of_le_of_lt (List.length_filterMap_le ..) G.few
      ads := Nat.lt_of_le_of_lt (List.length_filterMap_le ..) G.few }
  named := G.named
  room := by have := G.few; omega

/-- **For every request at the newer defaults the selector returns a list, and it is one that `SlotSpread` describes.** So also at these defaults: each ad stands between two posts that X's rule allows next to it, there are at least three
posts between two ads and at most nine ads, and posts are lost only as `lost` says. -/
theorem dec23_blended (C : Configured dec23 R q fs) (S : Shows R q fs c) (L : Linked R q) (G : Page R cs place key plan) (kinds : ∀ i ∈ cs, ∀ x, i.item = .other x → R.kind x ∈ known) (n : Nat) :
    ∃ r, runSelector published R (n+260) q cs = .ok r ∧ SlotSpread.Blended R cs r := SlotSpread.comes_back (dec23_request C S L G kinds) n

/-- **The rule for lost posts is that of the older release**: with `k` ads in the list, `n ≤ 35` posts lose exactly `n + k - 35`, or none. What the newer defaults change is `k`, and where the ads stand. -/
theorem dec23_lost (C : Configured dec23 R q fs) (S : Shows R q fs c) (L : Linked R q) (G : Page R cs place key plan) (kinds : ∀ i ∈ cs, ∀ x, i.item = .other x → R.kind x ∈ known) {n : Nat} {r : Selected X}
    (ran : runSelector published R (n+260) q cs = .ok r) (page : (postsOf cs).length ≤ 35) : (postsOf cs).length - (postsOf r.items).length = (postsOf cs).length + (adsOf R r.items).length - 35 :=
  SlotSpread.lost_exactly (dec23_request C S L G kinds) ran page

/-! ## Requests without a change -/

/-- `R`, where `for_request` answers `v`. The selector gets the load from this call. -/
def withAnswer (R : Reads X) (v : Val X) : Reads X := { R with
  function := fun f as => match f, as with
    | "UserAdLoad::for_request", [.query _] => v
    | _, _ => R.function f as }

/-- **If the load is the default in both releases, so is the list**, for every page, with any text of the selector and any fuel. `R` is what the selector reads apart from the load, and is the same on both sides. That is the assumption here:
the three changed switches reach the selector only through `for_request`. In both releases no other file reads them, except that the viewer state is looked up only if one of them is set. `check.py` checks this in the sources. `one`
says that both releases read `1.0` as the same float. -/
theorem same_list {R18 R23 : Reads X} {a b : Val X} (e18 : loadOf R18 q = .ok (defaultLoad R18).val) (e23 : loadOf R23 q = .ok (defaultLoad R23).val) (one : R18.literal 10 1 = R23.literal 10 1)
    (ha : loadOf R18 q = .ok a) (hb : loadOf R23 q = .ok b) (R : Reads X) (T : Texts) (n : Nat) (cs : List (FeedItem X)) : runSelector T (withAnswer R a) n q cs = runSelector T (withAnswer R b) n q cs := by
  have d : (defaultLoad R18 : Load) = defaultLoad R23 := congrArg (fun k => ({ keep := k } : Load)) one
  have s : a = b := by
    rw [e18] at ha; rw [e23] at hb
    exact (Except.ok.inj ha).symm.trans ((congrArg (fun l : Load => (l.val : Val X)) d).trans (Except.ok.inj hb))
  rw [s]

section
variable {R18 R23 : Reads X} {fs18 fs23 : List (String × Val X)} {a b : Val X} (C18 : Configured dec18 R18 q fs18) (C23 : Configured dec23 R23 q fs23) (S : Shows R23 q fs23 c) (one : R18.literal 10 1 = R23.literal 10 1)
  (ha : loadOf R18 q = .ok a) (hb : loadOf R23 q = .ok b)
include C18 C23 S one ha hb

/-- **A Premium or Premium+ viewer gets the same list in both releases, for every page**, if the same posts and ads reach the selector. -/
theorem premium_same (p : c.premium = true) (R : Reads X) (T : Texts) (n : Nat) (cs : List (FeedItem X)) : runSelector T (withAnswer R a) n q cs = runSelector T (withAnswer R b) n q cs :=
  same_list (dec18_load C18) (premium_kept C23 S p) one ha hb R T n cs

/-- **So does every request that is not for For You.** -/
theorem other_kind_same (p : c.type ≠ .forYou) (R : Reads X) (T : Texts) (n : Nat) (cs : List (FeedItem X)) : runSelector T (withAnswer R a) n q cs = runSelector T (withAnswer R b) n q cs :=
  same_list (dec18_load C18) (other_kind C23 S p) one ha hb R T n cs
end

/-! ## The pairs of `World` meet all of this -/

theorem linked18 {c : Case} (small : InRange c) (q : Query Thing) : Linked (paired dec18 c) q := by
  have P := dec18_is.1 (configured18 small q).1
  obtain ⟨a, says, none_, -⟩ := P.says
  exact LoadProof.with_load_linked says none_ (on := false) (ids := []) (user := 0) (P.at_ "EnableAdsOnlyTimeline" rfl) (P.at_ "AdsOnlyTimelineViewerIds" rfl) rfl

theorem linked23 {c : Case} (small : InRange c) (q : Query Thing) : Linked (paired dec23 c) q := by
  have C := (configured23 small q).1
  exact LoadProof.with_load_linked (says23 C (shows (R := switched dec23 c) rfl small q)) (no_tiers23 _ c) (on := false) (ids := []) (user := 0) (C.at23 "EnableAdsOnlyTimeline" rfl) (C.at23 "AdsOnlyTimelineViewerIds" rfl) rfl

/-- The items are posts and ads. -/
def PostsAndAds (cs : List I) : Prop := ∀ i ∈ cs, (∃ p, i.item = .post p) ∨ ∃ x, i.item = .other x ∧ x.kind = "Ad"

theorem kinds_known (ds : Rs) (c : Case) {cs : List I} (only : PostsAndAds cs) : ∀ i ∈ cs, ∀ x, i.item = .other x → (paired ds c).kind x ∈ known := by
  intro i m x e
  rcases only i m with ⟨p, h⟩ | ⟨y, h, k⟩
  · rw [h] at e; cases e
  · rw [h] at e; injection e with e; subst e; show "Item::" ++ y.kind ∈ known; rw [k]; decide

theorem page_of (ds : Rs) (c : Case) {cs : List I} (only : PostsAndAds cs) (near : SlotProof.Near Thing.place (adsOf (paired ds c) cs)) (few : cs.length < 2 ^ 61) :
    Page (paired ds c) cs Thing.place Thing.id fun _ => [] where
  planned _ := by
    have none_ : framesOf cs = [] := List.filterMap_eq_nil_iff.2 fun i m => by rcases only i m with ⟨p, h⟩ | ⟨x, h, -⟩ <;> simp [h]
    rw [SlotProof.parts_frames, none_]; rfl
  fits _ := ⟨by decide, fun _ m => by cases m⟩
  typed :=
    { verdict := fun p => (SlotProof.small_typed {}).verdict p
      control := fun x => (SlotProof.small_typed {}).control x
      wish := fun x => (SlotProof.small_typed {}).wish x
      keywords := fun x a b => (SlotProof.small_typed {}).keywords x a b }
  hash a b := ⟨_, rfl⟩
  near := near
  named _ := rfl
  few := few

/-- **Any posts and any ads, in both releases**: the run comes back with a list that `SlotSpread` describes. The first four ads wish for places less than 2^31 apart. So the theorems for every page speak of these requests, and their
assumptions do not contradict each other. -/
theorem any_page {c : Case} (small : InRange c) {cs : List I} (only : PostsAndAds cs) (near : ∀ ds, SlotProof.Near Thing.place (adsOf (paired ds c) cs)) (few : cs.length < 2 ^ 61) :
    (∃ r, runSelector published (paired dec18 c) 260 BlenderProof.Small.query cs = .ok r ∧ SlotSpread.Blended (paired dec18 c) cs r) ∧
    ∃ r, runSelector published (paired dec23 c) 260 BlenderProof.Small.query cs = .ok r ∧ SlotSpread.Blended (paired dec23 c) cs r :=
  ⟨SlotSpread.comes_back (LoadProof.published_request (dec18_is.1 (configured18 small _).2) (linked18 small _) (page_of dec18 c only (near dec18) few) (kinds_known dec18 c only)) 0,
   dec23_blended (configured23 small _).2 (shows (R := paired dec23 c) rfl small _) (linked23 small _) (page_of dec23 c only (near dec23) few) (kinds_known dec23 c only) 0⟩

end ReleaseComparison.Slots
