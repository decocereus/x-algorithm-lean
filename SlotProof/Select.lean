import SlotProof.Choose
import BlenderProof.NoAdsRun

/-!
**`select` with ads, up to the ads blender.** The same texts as in `BlenderProof.NoAds`, for any list of ads.
-/
namespace SlotProof
open Bridge (Rs)
open ServerProof (FeedItem Item Query)
open BlenderProof ForYou

variable {X : Type} (R : Reads X)

theorem not_ads_onlyA (q : Query X) {b gap fs} (H : Asked R q b gap fs) (n : Nat) (E : List (String × Val X)) (s : St X) :
    seq (eval published R (n+40)) (selectText 0 1) (⟨("self", selfV) :: ("query", .query q) :: E, "BlenderSelector", "selector"⟩ :: s) = .ok .unit (⟨("self", selfV) :: ("query", .query q) :: E, "BlenderSelector", "selector"⟩ :: s) :=
  not_ads_only R q H n E s

attribute [local irreducible] opt in
set_option maxRecDepth 8000 in
theorem splitsA (q : Query X) (cs : List (FeedItem X)) (hk : ∀ i ∈ cs, ∀ x, i.item = .other x → R.kind x ∈ known) (n : Nat) (s : St X) :
    seq (eval published R (n+40)) (selectText 1 1) (⟨[("self", selfV), ("query", .query q), ("candidates", .list (cs.map (BlenderProof.itemV R)))], "BlenderSelector", "selector"⟩ :: s)
     = .ok .unit (⟨apartA (partsOf R cs) (partsOf R cs).ads (opt ((partsOf R cs).carousel.map .load)) (.list ((partsOf R cs).posts.map .post)) q (leave (.list (cs.map (BlenderProof.itemV R)))), "BlenderSelector", "selector"⟩ :: s) := by
  have hp := partitions R cs hk
  simp only [Parts.val] at hp
  have hp := fun e t k => hp ⟨e, t, "selector"⟩ rfl s k
  simp only [↓run_call, named, typeIn, String.reduceEq, reduceIte, at_partition] at hp
  simp only [selectText, statements, bodyOf, Src.select, apartA]
  generalize opt ((partsOf R cs).carousel.map .load) = a at hp ⊢
  generalize opt ((partsOf R cs).push.map .load) = b at hp ⊢
  generalize opt ((partsOf R cs).survey.map .load) = c at hp ⊢
  blends [leave_query, at_partition, hp, bindFields, fieldOf]

variable (P : Parts X) (ads : List X)

theorem one_carouselA (q : Query X) (cs v : Val X) (n : Nat) (s : St X) :
    seq (eval published R (n+40)) (selectText 2 1) (⟨apartA P ads (opt (P.carousel.map .load)) v q cs, "BlenderSelector", "selector"⟩ :: s)
     = .ok .unit (⟨("video_carousel", opt ((if P.whoToFollow = [] then P.carousel else none).map .load)) :: apartA P ads (opt (P.carousel.map .load)) v q cs, "BlenderSelector", "selector"⟩ :: s) := by
  simp only [selectText, statements, bodyOf, Src.select, apartA]
  generalize opt (P.push.map .load) = y
  generalize opt (P.survey.map .load) = z
  have at_drop : published.function "selector" "drop_carousel_if_who_to_follow_present" = some ("selector", Src.dropCarouselIfWhoToFollowPresent) := rfl
  cases P.carousel with
  | none => cases P.whoToFollow <;> blends [at_drop, Src.dropCarouselIfWhoToFollowPresent, ↓run_higher, ↓run_clos, lastFn, higher, ↓BlenderProof.run_look_addr]
  | some x => cases P.whoToFollow <;> blends [at_drop, Src.dropCarouselIfWhoToFollowPresent, ↓run_higher, ↓run_clos, lastFn, higher, ↓BlenderProof.run_look_addr, ↓BlenderProof.run_closure_at, leave_load]

theorem countedA (ps : List Entry.Post) (q : Query X) (cs vc vc' : Val X) (n : Nat) (s : St X) :
    seq (eval published R (n+40)) (selectText 3 4) (⟨("video_carousel", vc') :: apartA P ads vc (.list (ps.map .post)) q cs, "BlenderSelector", "selector"⟩ :: s)
     = .ok .unit (⟨("slot_spread_blender", .moved) :: ("time_gap_blender", .moved) :: ("input_ads", .list (ads.map .load)) :: ("input_post_count", nat ps.length) :: ("video_carousel", vc') :: apartA P ads vc (.list (ps.map .post)) q cs, "BlenderSelector", "selector"⟩ :: s) := by
  have copies : (Val.list (ads.map .load) : Val X).copy = .ok (.list (ads.map .load)) := by
    have : (Val.list (ads.map .load) : Val X).holds true true = false := by
      show anyHolds true true (ads.map .load) = false
      induction ads with
      | nil => rfl
      | cons x xs ih => simpa [anyHolds, Val.holds] using ih
    unfold Val.copy; rw [this]; rfl
  simp only [selectText, statements, bodyOf, Src.select, apartA]
  generalize opt (P.push.map .load) = y
  generalize opt (P.survey.map .load) = z
  blends [nameOf, List.length_map, copies]

set_option maxRecDepth 8000 in
theorem choosesA {q : Query X} {gap fs} (H : Asked R q "slot_spread" gap fs) (n : Nat) (s : St X) (vc vc' posts cs : Val X) (k : Nat) :
    seq (eval published R (n+40)) (selectText 7 1) (⟨("slot_spread_blender", .moved) :: ("time_gap_blender", .moved) :: ("input_ads", .list (ads.map .load)) :: ("input_post_count", nat k) :: ("video_carousel", vc') :: apartA P ads vc posts q cs, "BlenderSelector", "selector"⟩ :: s)
     = .ok .unit (⟨pickedA ads (chosen R q gap fs "slot_spread") k vc' (apartA P ads vc posts q cs), "BlenderSelector", "selector"⟩ :: s) := by
  obtain ⟨i, hg⟩ := H.gap
  have hb := H.blender
  simp only [selectText, statements, bodyOf, Src.select, apartA, pickedA]
  generalize opt (P.push.map .load) = x
  generalize opt (P.survey.map .load) = y
  choice [H.params, hb, hg, params_read R H, chosen]
end SlotProof
