import BlenderProof.Closures

/-!
**A request without ads, up to the blended feed.** `select` runs its first eleven statements from their text, for every value of `AdsBlenderType` and any
number of posts. Each of the six ads blenders then gives all posts back, in their order.
-/
namespace BlenderProof
open Bridge (Rs)
open ServerProof (FeedItem Item Query)
open ForYou
variable {X : Type} (R : Reads X)

mutual
theorem borrow_free (v : Val X) : v.borrow.holds true false = false := by
  cases v with
  | some v => simpa [Val.borrow, Val.holds] using borrow_free v
  | list vs => simpa [Val.borrow, Val.holds] using borrows_free vs
  | tup vs => simpa [Val.borrow, Val.holds] using borrows_free vs
  | con n vs => simpa [Val.borrow, Val.holds] using borrows_free vs
  | struct n fs => simpa [Val.borrow, Val.holds] using borrowFields_free fs
  | _ => simp [Val.borrow, Val.holds]
theorem borrows_free (vs : List (Val X)) : anyHolds true false (borrows vs) = false := by
  cases vs with
  | nil => simp [borrows, anyHolds]
  | cons v vs => simp [borrows, anyHolds, borrow_free v, borrows_free vs]
theorem borrowFields_free (fs : List (String × Val X)) : anyField true false (borrowFields fs) = false := by
  cases fs with
  | nil => simp [borrowFields, anyField]
  | cons p fs => obtain ⟨f, v⟩ := p; simp [borrowFields, anyField, borrow_free v, borrowFields_free fs]
end

/-- What a request without ads needs from outside: the switches have values of their type. `b` is the setting of the blender, `gap` the one of `time_gap`. -/
structure Asked (R : Reads X) (q : Query X) (b : String) (gap : Int) (fs : List (String × Val X)) : Prop where
  params : (R.field (.query q) "params").borrow = .struct "Params" fs
  notAdsOnly : (R.method "is_ads_only_timeline" (.query q) []).borrow = .bool false
  blender : (R.method "get" (.struct "Params" fs) [.tag "AdsBlenderType"]).borrow = .str b
  gap : ∃ i, (R.method "get" (.struct "Params" fs) [.tag "AdsTimeGapMinOrganicGap"]).borrow = .int gap i

abbrev selfV : Val X := .struct "BlenderSelector" [("safe_gap_blender", .struct "SafeGapAdsBlender" [("result_size", nat 35)]), ("partition_organic_blender", .tag "PartitionOrganicAdsBlender"),
  ("multi_risk_blender", .tag "MultiRiskAdsBlender"), ("least_movement_blender", .tag "LeastMovementAdsBlender")]


theorem leave_query (q : Query X) : leave (.query q : Val X) = .query q := rfl
theorem leave_self : leave (selfV : Val X) = selfV := rfl
theorem run_look_field (ev : Rs → M X (Val X)) (e g) (s : St X) : look R ev (.field e g) s = (do let v ← look R ev e; let w ← lift (field R g v); pure w.borrow : M X (Val X)) s := rfl
theorem run_look_addr (ev : Rs → M X (Val X)) (e) (s : St X) : look R ev (.addr e) s = look R ev e s := rfl

variable (ps : List Entry.Post) (P : Parts X)
/-- The variables of `select` once the items are apart. -/
abbrev apart (vc : Val X) (posts : Val X) (q : Query X) (cs : Val X) : List (String × Val X) :=
  [("video_carousel", vc), ("feed_survey", opt (P.survey.map .load)), ("frames", .list (P.frames.map .frame)), ("push_to_home", opt (P.push.map .load)), ("prompts", .list (P.prompts.map .load)),
   ("wtf_modules", .list (P.whoToFollow.map .load)), ("ads", .list []), ("posts", posts), ("self", selfV), ("query", .query q), ("candidates", cs)]

abbrev selectText (k m : Nat) : Rs := statements k m (bodyOf Src.select)

theorem not_ads_only (q : Query X) {b gap fs} (H : Asked R q b gap fs) (n : Nat) (E : List (String × Val X)) (s : St X) :
    seq (eval published R (n+40)) (selectText 0 1) (⟨("self", selfV) :: ("query", .query q) :: E, "BlenderSelector", "selector"⟩ :: s) = .ok .unit (⟨("self", selfV) :: ("query", .query q) :: E, "BlenderSelector", "selector"⟩ :: s) := by
  have m : published.method "" "is_ads_only_timeline" = none := rfl
  simp only [selectText, statements, bodyOf, Src.select]
  blends [leave_query, H.notAdsOnly, show outsideMethod "is_ads_only_timeline" = true from by decide, reduceIte, Val.owns, Val.holds, List.length_cons, Nat.sub_self, List.drop_zero]

attribute [local irreducible] opt in
set_option maxRecDepth 8000 in
theorem splits (q : Query X) (cs : List (FeedItem X)) (hk : ∀ i ∈ cs, ∀ x, i.item = .other x → R.kind x ∈ known) (none : (partsOf R cs).ads = []) (n : Nat) (s : St X) :
    seq (eval published R (n+40)) (selectText 1 1) (⟨[("self", selfV), ("query", .query q), ("candidates", .list (cs.map (itemV R)))], "BlenderSelector", "selector"⟩ :: s)
     = .ok .unit (⟨apart (partsOf R cs) (opt ((partsOf R cs).carousel.map .load)) (.list ((partsOf R cs).posts.map .post)) q (leave (.list (cs.map (itemV R)))), "BlenderSelector", "selector"⟩ :: s) := by
  have hp := partitions R cs hk
  simp only [Parts.val, none, List.map_nil] at hp
  have hp := fun e t k => hp ⟨e, t, "selector"⟩ rfl s k
  simp only [↓run_call, named, typeIn, String.reduceEq, reduceIte, at_partition] at hp
  simp only [selectText, statements, bodyOf, Src.select, apart]
  generalize opt ((partsOf R cs).carousel.map .load) = a at hp ⊢
  generalize opt ((partsOf R cs).push.map .load) = b at hp ⊢
  generalize opt ((partsOf R cs).survey.map .load) = c at hp ⊢
  blends [leave_query, at_partition, hp, bindFields, fieldOf]

/-- `run_closure`, with lengths that `simp` checks. -/
theorem run_closure_at (T : Texts) (ev : Rs → M X (Val X)) (a k : Nat) (ps b : Rs) (vs : List (Val X)) (f : Frame X) (s : St X) (ha : s.length = a) (hk : f.env.length = k) :
    applyTo T R ev (.clo a k ps b) vs (f :: s) = match bindPats ps vs with
    | .error w => .no w
    | .ok .none => .no .stuck
    | .ok (.some e) => match ev b ({ f with env := e ++ f.env } :: s) with
      | .ok v t | .ret v t => .ok v (trim k t)
      | .brk _ | .cont _ => .no .stuck
      | .no w => .no w := by subst ha hk; exact run_closure ..

theorem leave_load (x : X) : leave (.some (.load x) : Val X) = .some (.load x) := rfl
theorem one_carousel (q : Query X) (cs v : Val X) (n : Nat) (s : St X) :
    seq (eval published R (n+40)) (selectText 2 1) (⟨apart P (opt (P.carousel.map .load)) v q cs, "BlenderSelector", "selector"⟩ :: s)
     = .ok .unit (⟨("video_carousel", opt ((if P.whoToFollow = [] then P.carousel else none).map .load)) :: apart P (opt (P.carousel.map .load)) v q cs, "BlenderSelector", "selector"⟩ :: s) := by
  simp only [selectText, statements, bodyOf, Src.select, apart]
  generalize opt (P.push.map .load) = y
  generalize opt (P.survey.map .load) = z
  have at_drop : published.function "selector" "drop_carousel_if_who_to_follow_present" = some ("selector", Src.dropCarouselIfWhoToFollowPresent) := rfl
  cases P.carousel with
  | none => cases P.whoToFollow <;> blends [at_drop, Src.dropCarouselIfWhoToFollowPresent, ↓run_higher, ↓run_clos, lastFn, higher, ↓run_look_addr]
  | some x => cases P.whoToFollow <;> blends [at_drop, Src.dropCarouselIfWhoToFollowPresent, ↓run_higher, ↓run_clos, lastFn, higher, ↓run_look_addr, ↓run_closure_at, leave_load]

theorem counted (q : Query X) (cs vc vc' : Val X) (n : Nat) (s : St X) :
    seq (eval published R (n+40)) (selectText 3 4) (⟨("video_carousel", vc') :: apart P vc (.list (ps.map .post)) q cs, "BlenderSelector", "selector"⟩ :: s)
     = .ok .unit (⟨("slot_spread_blender", .moved) :: ("time_gap_blender", .moved) :: ("input_ads", .list []) :: ("input_post_count", nat ps.length) :: ("video_carousel", vc') :: apart P vc (.list (ps.map .post)) q cs, "BlenderSelector", "selector"⟩ :: s) := by
  simp only [selectText, statements, bodyOf, Src.select, apart]
  generalize opt (P.push.map .load) = y
  generalize opt (P.survey.map .load) = z
  blends [nameOf, List.length_map, show (Val.list [] : Val X).copy = .ok (.list []) from rfl]

theorem leave_borrow (v : Val X) : leave v.borrow = v.borrow := by unfold leave Val.owns; rw [borrow_free]; rfl
theorem params_read {q : Query X} {b gap fs} (H : Asked R q b gap fs) : borrowFields fs = fs := by
  have := congrArg Val.borrow H.params; rw [borrow_borrow, H.params] at this; simpa [Val.borrow] using this.symm

theorem run_look_call (ev : Rs → M X (Val X)) (e m t as) (s : St X) : look R ev (.mcall e m t as) s = (do let v ← ev (.mcall e m t as); pure v.borrow : M X (Val X)) s := rfl

/-- The two variables that only some settings fill, and the blender that `select` calls. -/
def chosen (R : Reads X) (q : Query X) (gap : Int) (fs : List (String × Val X)) (b : String) : Val X × Val X × Val X :=
  let param (s : String) := (R.method "get" (.struct "Params" fs) [.tag s]).borrow
  let slot : Val X := .struct "SlotSpreadAdsBlender" [("load", (R.function "UserAdLoad::for_request" [.query q]).borrow)]
  let time : Val X := .struct "TimeGapAdsBlender" [("config", .struct "TimeGapConfig" [("t_sec", param "AdsTimeGapTSec"), ("clamp_lo", param "AdsTimeGapClampLo"),
    ("clamp_hi", param "AdsTimeGapClampHi"), ("min_organic_gap", .int (wrap gap 64 false) false)])]
  if b = "safe_gap" then (.struct "SafeGapAdsBlender" [("result_size", nat 35)], .moved, .moved) else if b = "multi_risk" then (.tag "MultiRiskAdsBlender", .moved, .moved)
  else if b = "slot_spread" then (slot, slot, .moved) else if b = "least_movement" then (.tag "LeastMovementAdsBlender", .moved, .moved)
  else if b = "time_gap" then (time, .moved, time) else (.tag "PartitionOrganicAdsBlender", .moved, .moved)

/-- The variables of `select` after the choice. -/
abbrev picked (v : Val X × Val X × Val X) (k : Nat) (vc' : Val X) (r : List (String × Val X)) : List (String × Val X) :=
  ("blender", v.1) :: ("slot_spread_blender", v.2.1) :: ("time_gap_blender", v.2.2) :: ("input_ads", .list []) :: ("input_post_count", nat k) :: ("video_carousel", vc') :: r

macro "choice" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| blends [$ls,*, leave_query, ↓run_look_field, ↓run_look_addr, ↓run_look_call, field, no_get, ↓run_arm, borrowFields, fieldOf, castTo, leave_borrow, borrow_borrow, anyField, borrow_free,
    show outsideMethod "get" = true from by decide, show outsideFunction "UserAdLoad::for_request" = true from by decide, show published.function "selector" "UserAdLoad::for_request" = none from rfl,
    show published.constant "AdsBlenderType" = none from rfl,
    show published.constant "AdsTimeGapTSec" = none from rfl,
    show published.constant "AdsTimeGapClampLo" = none from rfl,
    show published.constant "AdsTimeGapClampHi" = none from rfl,
    show published.constant "AdsTimeGapMinOrganicGap" = none from rfl])

set_option maxRecDepth 8000 in
theorem chooses {q : Query X} {b gap fs} (H : Asked R q b gap fs) (n : Nat) (s : St X) (vc vc' posts cs : Val X) (k : Nat) :
    seq (eval published R (n+40)) (selectText 7 1) (⟨("slot_spread_blender", .moved) :: ("time_gap_blender", .moved) :: ("input_ads", .list []) :: ("input_post_count", nat k) :: ("video_carousel", vc') :: apart P vc posts q cs, "BlenderSelector", "selector"⟩ :: s)
     = .ok .unit (⟨picked (chosen R q gap fs b) k vc' (apart P vc posts q cs), "BlenderSelector", "selector"⟩ :: s) := by
  obtain ⟨i, hg⟩ := H.gap
  have hb := H.blender
  simp only [selectText, statements, bodyOf, Src.select, apart, picked]
  generalize opt (P.push.map .load) = x
  generalize opt (P.survey.map .load) = y
  by_cases h1 : b = "partition_organic_low_risk"
  · subst h1; choice [H.params, hb, hg, params_read R H, chosen]
  by_cases h2 : b = "safe_gap"
  · subst h2; choice [H.params, hb, hg, params_read R H, chosen]
  by_cases h3 : b = "multi_risk"
  · subst h3; choice [H.params, hb, hg, params_read R H, chosen]
  by_cases h4 : b = "slot_spread"
  · subst h4; choice [H.params, hb, hg, params_read R H, chosen]
  by_cases h5 : b = "least_movement"
  · subst h5; choice [H.params, hb, hg, params_read R H, chosen]
  by_cases h6 : b = "time_gap"
  · subst h6; choice [H.params, hb, hg, params_read R H, chosen]
  · choice [H.params, hb, hg, params_read R H, chosen, h2, h3, h4, h5, h6, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6]

/-- What `query.ad_drops.extend` does: it reads its argument. -/
theorem run_drops (ev : Rs → M X (Val X)) (as : Rs) (s : St X) : step published R ev (.mcall (.field (.var "query") "ad_drops") "extend" .nil as) s = (do let _ ← args ev as; pure .unit : M X (Val X)) s := by
  rw [run_method]; unfold callMethod; simp only [true_and, reduceIte]

/-- `to_items`, as the texts reach it. -/
theorem items_text (k : Nat) (f : Frame X) (s : St X) :
    runText (eval published R (k+20)) "" "util" Src.postsToFeedItems [.list (ps.map .post)] (f :: s) = .ok (.list (numbered ps)) (f :: s) := by
  have := to_items R ps f s k
  rw [run_call] at this
  exact this

theorem leave_free {v : Val X} (h : v.holds true false = false) : leave v = v := by unfold leave Val.owns; rw [h]; rfl
theorem run_look_path (ev : Rs → M X (Val X)) (p) (s : St X) : look R ev (.path p) s = (do let v ← ev (.path p); pure v.borrow : M X (Val X)) s := rfl
theorem run_look_index (ev : Rs → M X (Val X)) (e i) (s : St X) : look R ev (.index e i) s = (do let v ← look R ev e; let i ← ev i; let w ← lift (index v i); pure w.borrow : M X (Val X)) s := rfl
theorem run_from (T : Texts) (ev : Rs → M X (Val X)) (a) (s : St X) (h : (a = Rs.nil) = False) : step T R ev (.range a .nil) s = (do let v ← ev a; pure (.con "From" [v]) : M X (Val X)) s := by
  show (if a = .nil then _ else if Rs.nil = Rs.nil then _ else _ : M X (Val X)) s = _
  rw [ite_eq_right (by simpa using h), ite_eq_left rfl]
theorem far4 (n : Nat) : (n + 1 + 1 + 1 + 1 = n) = False := by simp; omega
theorem far5 (n : Nat) : (n + 1 + 1 + 1 + 1 + 1 = n) = False := by simp; omega
theorem run_mapM0 (f : Val X → M X (Val X)) (s : St X) : mapM f [] s = .ok [] s := rfl

/-- Run a blender from its call in `select` to its answer. -/
macro "without_ads" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  blends [$ls,*, ↓run_drops, ↓through_struct, leave_free, ↓run_look_path, ↓run_look_index, ↓run_higher, ↓run_clos, lastFn, higher, ↓run_mapM0, ↓run_from, far4, far5, index, Int.toNat_natCast, Int.toNat_zero, Nat.le_refl, Nat.zero_le, List.drop_nil, List.length_nil, show published.constant "METRICS" = none from rfl,
    show published.method "METRICS" "emit_serving_limitation" = none from rfl, show published.method "METRICS" "emit_page" = none from rfl, leave_query, leave_borrow, borrow_borrow, borrowFields, anyField, borrow_free, ↓run_look_field, ↓run_look_addr, ↓run_field, field, fieldOf, items_text, at_items, Src.blendAds, Src.blendInnerWithDrops, Src.blendInner, Src.minPostsForAds,
    show published.function "selector" "Vec::new" = none from rfl, show published.function "ads" "record_post_verdict_stats" = none from rfl, show published.function "ads" "record_ad_risk_stats" = none from rfl,
    show published.constant "MIN_POSTS_FOR_ADS" = some Src.minPostsForAds from rfl]))

/-- The variables of `select` after the ads blender, other than `blended`. -/
abbrev after (v : Val X × Val X × Val X) (vc vc' : Val X) (q : Query X) (cs : Val X) : List (String × Val X) :=
  ("drops", .list []) :: picked v ps.length vc' (apart P vc (leave (.list (ps.map .post))) q cs)

set_option maxRecDepth 8000 in
theorem blends_partition (q : Query X) (s : St X) (vc vc' cs a b : Val X) (n : Nat) :
    seq (eval published R (n+70)) (selectText 8 3) (⟨picked (.tag "PartitionOrganicAdsBlender", a, b) ps.length vc' (apart P vc (.list (ps.map .post)) q cs), "BlenderSelector", "selector"⟩ :: s)
     = .ok .unit (holding (after ps P (.tag "PartitionOrganicAdsBlender", a, b) vc vc' q cs) "BlenderSelector" s (numbered ps)) := by
  simp only [selectText, statements, bodyOf, Src.select, apart, picked, after, holding]
  generalize opt (P.push.map .load) = x
  generalize opt (P.survey.map .load) = y
  without_ads [Src.partitionOrganic,
    Src.partitionBlend,
    show published.method "PartitionOrganicAdsBlender" "blend" = some ("ads", Src.blendAds) from rfl,
    show published.method "PartitionOrganicAdsBlender" "blend_inner_with_drops" = some ("ads", Src.blendInnerWithDrops) from rfl,
    show published.method "PartitionOrganicAdsBlender" "blend_inner" = some ("partition_organic", Src.partitionOrganic) from rfl,
    show published.function "partition_organic" "blend_impl" = some ("partition_organic", Src.partitionBlend) from rfl,
    show published.function "partition_organic" "emit_serving_limitation" = none from rfl]

set_option maxRecDepth 8000 in
theorem blends_safe_gap (q : Query X) (s : St X) (vc vc' cs a b : Val X) (n : Nat) :
    seq (eval published R (n+70)) (selectText 8 3) (⟨picked (.struct "SafeGapAdsBlender" [("result_size", nat 35)], a, b) ps.length vc' (apart P vc (.list (ps.map .post)) q cs), "BlenderSelector", "selector"⟩ :: s)
     = .ok .unit (holding (after ps P (.struct "SafeGapAdsBlender" [("result_size", nat 35)], a, b) vc vc' q cs) "BlenderSelector" s (numbered ps)) := by
  simp only [selectText, statements, bodyOf, Src.select, apart, picked, after, holding]
  generalize opt (P.push.map .load) = x
  generalize opt (P.survey.map .load) = y
  without_ads [Src.safeGap,
    Src.safeGapBlend,
    show published.method "SafeGapAdsBlender" "blend" = some ("ads", Src.blendAds) from rfl,
    show published.method "SafeGapAdsBlender" "blend_inner_with_drops" = some ("ads", Src.blendInnerWithDrops) from rfl,
    show published.method "SafeGapAdsBlender" "blend_inner" = some ("safe_gap", Src.safeGap) from rfl,
    show published.function "safe_gap" "blend_impl" = some ("safe_gap", Src.safeGapBlend) from rfl,
    show published.function "safe_gap" "emit_serving_limitation" = none from rfl]

set_option maxRecDepth 8000 in
theorem blends_time_gap (q : Query X) (s : St X) (vc vc' cs a b : Val X) (n : Nat) (c : Val X) (free : c.holds true false = false) (look : c.borrow = c) :
    seq (eval published R (n+70)) (selectText 8 3) (⟨picked (.struct "TimeGapAdsBlender" [("config", c)], a, b) ps.length vc' (apart P vc (.list (ps.map .post)) q cs), "BlenderSelector", "selector"⟩ :: s)
     = .ok .unit (holding (after ps P (.struct "TimeGapAdsBlender" [("config", c)], a, b) vc vc' q cs) "BlenderSelector" s (numbered ps)) := by
  simp only [selectText, statements, bodyOf, Src.select, apart, picked, after, holding]
  generalize opt (P.push.map .load) = x
  generalize opt (P.survey.map .load) = y
  without_ads [Src.timeGap,
    Src.timeGapBlend,
    show published.method "TimeGapAdsBlender" "blend" = some ("ads", Src.blendAds) from rfl,
    show published.method "TimeGapAdsBlender" "blend_inner_with_drops" = some ("ads", Src.blendInnerWithDrops) from rfl,
    show published.method "TimeGapAdsBlender" "blend_inner" = some ("time_gap", Src.timeGap) from rfl,
    show published.function "time_gap" "blend_impl" = some ("time_gap", Src.timeGapBlend) from rfl,
    show published.function "time_gap" "emit_serving_limitation" = none from rfl,
    free,
    look]

set_option maxRecDepth 8000 in
theorem blends_multi_risk (q : Query X) (s : St X) (vc vc' cs a b : Val X) (n : Nat) :
    seq (eval published R (n+70)) (selectText 8 3) (⟨picked (.tag "MultiRiskAdsBlender", a, b) ps.length vc' (apart P vc (.list (ps.map .post)) q cs), "BlenderSelector", "selector"⟩ :: s)
     = .ok .unit (holding (after ps P (.tag "MultiRiskAdsBlender", a, b) vc vc' q cs) "BlenderSelector" s (numbered ps)) := by
  simp only [selectText, statements, bodyOf, Src.select, apart, picked, after, holding]
  generalize opt (P.push.map .load) = x
  generalize opt (P.survey.map .load) = y
  without_ads [Src.multiRisk,
    Src.multiRiskBlend,
    show published.method "MultiRiskAdsBlender" "blend" = some ("ads", Src.blendAds) from rfl,
    show published.method "MultiRiskAdsBlender" "blend_inner_with_drops" = some ("multi_risk", Src.multiRisk) from rfl,
    show published.function "multi_risk" "blend_with_drops" = some ("multi_risk", Src.multiRiskBlend) from rfl,
    show published.function "multi_risk" "emit_serving_limitation" = none from rfl]

set_option maxRecDepth 8000 in
theorem blends_least_movement (q : Query X) (s : St X) (vc vc' cs a b : Val X) (n : Nat) :
    seq (eval published R (n+70)) (selectText 8 3) (⟨picked (.tag "LeastMovementAdsBlender", a, b) ps.length vc' (apart P vc (.list (ps.map .post)) q cs), "BlenderSelector", "selector"⟩ :: s)
     = .ok .unit (holding (after ps P (.tag "LeastMovementAdsBlender", a, b) vc vc' q cs) "BlenderSelector" s (numbered ps)) := by
  simp only [selectText, statements, bodyOf, Src.select, apart, picked, after, holding]
  generalize opt (P.push.map .load) = x
  generalize opt (P.survey.map .load) = y
  without_ads [Src.leastMovement,
    Src.leastBlendWithDrops,
    Src.leastBlend,
    show published.method "LeastMovementAdsBlender" "blend" = some ("ads", Src.blendAds) from rfl,
    show published.method "LeastMovementAdsBlender" "blend_inner_with_drops" = some ("least_movement", Src.leastMovement) from rfl,
    show published.function "least_movement" "blend_with_drops" = some ("least_movement", Src.leastBlendWithDrops) from rfl,
    show published.function "least_movement" "blend" = some ("least_movement", Src.leastBlend) from rfl,
    show published.function "least_movement" "emit_serving_limitation" = none from rfl]

set_option maxRecDepth 8000 in
theorem blends_slot_spread (q : Query X) (s : St X) (vc vc' cs a b : Val X) (n : Nat) (c : Val X) (free : c.holds true false = false) (look : c.borrow = c) :
    seq (eval published R (n+70)) (selectText 8 3) (⟨picked (.struct "SlotSpreadAdsBlender" [("load", c)], a, b) ps.length vc' (apart P vc (.list (ps.map .post)) q cs), "BlenderSelector", "selector"⟩ :: s)
     = .ok .unit (holding (after ps P (.struct "SlotSpreadAdsBlender" [("load", c)], a, b) vc vc' q cs) "BlenderSelector" s (numbered ps)) := by
  simp only [selectText, statements, bodyOf, Src.select, apart, picked, after, holding]
  generalize opt (P.push.map .load) = x
  generalize opt (P.survey.map .load) = y
  without_ads [Src.slotSpread,
    Src.blendWithLoad,
    Src.blend,
    show published.method "SlotSpreadAdsBlender" "blend" = some ("ads", Src.blendAds) from rfl,
    show published.method "SlotSpreadAdsBlender" "blend_inner_with_drops" = some ("slot_spread", Src.slotSpread) from rfl,
    show published.function "slot_spread" "blend_with_load" = some ("slot_spread", Src.blendWithLoad) from rfl,
    show published.function "slot_spread" "blend" = some ("slot_spread", Src.blend) from rfl,
    show published.function "slot_spread" "emit_serving_limitation" = none from rfl,
    free,
    look]

end BlenderProof
