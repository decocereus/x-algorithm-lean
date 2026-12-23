import SlotProof.BlendRun

/-!
**The slot-spread blender as `select` calls it.** From `blender.blend(posts, ads, &mut drops)` in the text of the selector down to `blend`, with ads in the request.
-/
namespace SlotProof
open Bridge (Rs)
open BlenderProof ForYou
open ServerProof (Query)

variable {X : Type} {R : Reads X} {place_ : X → Int}

/-- What the results on the slot-spread blender take from outside. -/
structure Fair (R : Reads X) (place : X → Int) (l : Load) (ps : List Entry.Post) (ads : List X) : Prop where
  typed : Typed R place
  hash : Hashes R
  near : Near place ads
  even : l.even = false
  gap : ∀ g, l.spacing = some g → g < 2 ^ 62
  first : l.first < 2 ^ 62
  posts : ps.length < 2 ^ 61
  ads : ads.length < 2 ^ 61

theorem places_few {B : List (Nat × Nat)} {n a : Nat} (Q : Places B n a) : B.length ≤ a := by
  suffices ∀ (B : List (Nat × Nat)) k, B.Pairwise (fun a b => a.1 < b.1 ∧ a.2 < b.2) → (∀ b ∈ B, k ≤ b.2 ∧ b.2 < a) → k ≤ a → B.length + k ≤ a by
    simpa using this B 0 Q.up (fun b m => ⟨Nat.zero_le _, (Q.inside b m).2⟩) (Nat.zero_le _)
  intro B; induction B with
  | nil => intro k _ _ h; simpa using h
  | cons b B ih =>
    intro k u i h
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 u
    have hb := i b (by simp)
    have := ih (k+1) h2 (fun c m => ⟨by have := (h1 c m).2; omega, (i c (by simp [m])).2⟩) (by omega)
    simp only [List.length_cons]; omega

theorem with_load {l : Load} {ps : List Entry.Post} {ads : List X} (F : Fair R place_ l ps ads) {rd : Ref} {m : Nat} {D : Val X → St X} (H : Hole rd m D) (n : Nat) :
    ∃ org B ds', Plan R ps ads org B ∧ ds'.length + B.length = ads.length ∧
    runText (eval published R (n+230)) "" "slot_spread" Src.blendWithLoad [.list (ps.map .post), .list (ads.map .load), nat 5, l.val, .ref rd] (D (.list [])) =
      .ok (.list (feedV ps ads org B)) (D (.list ds')) := by
  obtain ⟨org, B, ds', o, P, count, h⟩ := blend_runs F.typed F.hash (H.up ⟨[("first_drop", nat 0), ("scored_posts", leave (.list (ps.map .post))), ("ads", .list (ads.map .load)), ("min_posts", nat 5), ("load", l.val), ("drops", .ref rd)], "", "slot_spread"⟩)
    F.near l F.even F.gap F.first F.posts F.ads [] (by simp) (n+7)
  simp only [nat, Nat.add_assoc, Nat.reduceAdd, Int.cast_ofNat_Int] at h
  have e1 := l.leave (X := X)
  refine ⟨org, B, ds', P, by simpa using count, ?_⟩
  simp only [Src.blendWithLoad]
  sums [H.len, H.far, H.hits, inStack, e1, ↓h, ↓run_from, far4, Nat.zero_le]

variable (R) in
/-- The variables of `select` once the items are apart, with ads. -/
abbrev apartA (P : Parts X) (ads : List X) (vc posts : Val X) (q : Query X) (cs : Val X) : List (String × Val X) :=
  [("video_carousel", vc), ("feed_survey", opt (P.survey.map .load)), ("frames", .list (P.frames.map .frame)), ("push_to_home", opt (P.push.map .load)), ("prompts", .list (P.prompts.map .load)),
   ("wtf_modules", .list (P.whoToFollow.map .load)), ("ads", .list (ads.map .load)), ("posts", posts), ("self", selfV), ("query", .query q), ("candidates", cs)]
abbrev pickedA (ads : List X) (v : Val X × Val X × Val X) (k : Nat) (vc' : Val X) (r : List (String × Val X)) : List (String × Val X) :=
  ("blender", v.1) :: ("slot_spread_blender", v.2.1) :: ("time_gap_blender", v.2.2) :: ("input_ads", .list (ads.map .load)) :: ("input_post_count", nat k) :: ("video_carousel", vc') :: r
/-- The variables of `select` after the ads blender, other than `blended`. -/
abbrev afterA (ps : List Entry.Post) (P : Parts X) (ads : List X) (ds : Val X) (v : Val X × Val X × Val X) (vc vc' : Val X) (q : Query X) (cs : Val X) : List (String × Val X) :=
  ("drops", ds) :: pickedA ads v ps.length vc' (apartA P ads vc (leave (.list (ps.map .post))) q cs)

theorem call_blend (ev : Rs → M X (Val X)) (e as : Rs) (v : Val X) (file : String) (t : Rs) (s : St X) (h : t = Src.blendAds ∨ t = Src.slotSpread) : callText ev e as v file t s =
    (do let vs ← args ev as; runText ev (typeOf v) file t (v :: vs) : M X (Val X)) s := by rcases h with rfl | rfl <;> rfl

set_option maxRecDepth 8000 in
theorem slot_blends {l : Load} {ps : List Entry.Post} {ads : List X} (F : Fair R place_ l ps ads) (P : Parts X) (q : Query X) (vc vc' cs a b : Val X) (s : St X) (n : Nat) :
    ∃ org B ds', Plan R ps ads org B ∧ ds'.length + B.length = ads.length ∧
    seq (eval published R (n+250)) (selectText 8 3) (⟨pickedA ads (.struct "SlotSpreadAdsBlender" [("load", l.val)], a, b) ps.length vc' (apartA P ads vc (.list (ps.map .post)) q cs), "BlenderSelector", "selector"⟩ :: s)
     = .ok .unit (holding (afterA ps P ads (leave (.list ds')) (.struct "SlotSpreadAdsBlender" [("load", l.val)], a, b) vc vc' q cs) "BlenderSelector" s (feedV ps ads org B)) := by
  have e1 := l.leave (X := X)
  have e2 := l.look (X := X)
  simp only [selectText, statements, bodyOf, Src.select, apartA, pickedA, afterA, holding]
  generalize opt (P.push.map .load) = x
  generalize opt (P.survey.map .load) = y
  have H := hole_var [] (pickedA ads (.struct "SlotSpreadAdsBlender" [("load", l.val)], a, b) ps.length vc' [("video_carousel", vc), ("feed_survey", y), ("frames", .list (P.frames.map .frame)),
    ("push_to_home", x), ("prompts", .list (P.prompts.map .load)), ("wtf_modules", .list (P.whoToFollow.map .load)), ("ads", .list (ads.map .load)), ("posts", leave (.list (ps.map .post))), ("self", selfV), ("query", .query q), ("candidates", cs)]) "drops" "BlenderSelector" "selector" s
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.nil_append] at H
  have H := (H.up ⟨[("self", .struct "SlotSpreadAdsBlender" [("load", l.val)]), ("scored_posts", leave (.list (ps.map .post))), ("ads", .list (ads.map .load)), ("drops", .ref ⟨s.length, 17, []⟩)], "SlotSpreadAdsBlender", "ads"⟩).up
    ⟨[("self", leave (.struct "SlotSpreadAdsBlender" [("load", l.val)])), ("scored_posts", leave (.list (ps.map .post))), ("ads", .list (ads.map .load)), ("drops", .ref ⟨s.length, 17, []⟩)], "SlotSpreadAdsBlender", "slot_spread"⟩
  obtain ⟨org, B, ds', p, count, h⟩ := with_load F H (n+14)
  simp only [nat, Nat.add_assoc, Nat.reduceAdd, Int.cast_ofNat_Int, pickedA] at h
  refine ⟨org, B, ds', p, count, ?_⟩
  sums [List.length_map, e1, e2, ↓call_blend, Src.blendAds, Src.slotSpread, ↓h, ↓run_drops]
end SlotProof
