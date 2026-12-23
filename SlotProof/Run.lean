import SlotProof.Whole

/-!
**The text of the selector as a whole**, with the slot-spread blender and any ads.
-/
namespace SlotProof
open Bridge (Rs)
open ServerProof (FeedItem Item Query)
open BlenderProof ForYou

variable {X : Type} {R : Reads X} {place_ key : X → Int}

/-! ### What is put aside -/

/-- `Aside` for a list that may have ads. -/
structure Sorted (R : Reads X) (cs : List (FeedItem X)) (P : Parts X) : Prop where
  posts : P.posts = postsOf cs
  ads : P.ads = adsOf R cs
  isAd : ∀ x ∈ P.ads, R.kind x = "Item::Ad"
  few : P.posts.length + P.prompts.length + P.ads.length ≤ cs.length
  prompts : ∀ x ∈ P.prompts, R.kind x = "Item::Prompt"
  who : ∀ x ∈ P.whoToFollow, R.kind x = "Item::WhoToFollow"
  carousel : ∀ x, P.carousel = some x → R.kind x = "Item::VideoCarousel"
  push : ∀ x, P.push = some x → R.kind x = "Item::PushToHome"
  survey : ∀ x, P.survey = some x → R.kind x = "Item::FeedSurvey"

theorem sorted_add {cs : List (FeedItem X)} {P : Parts X} (F : Sorted R cs P) (i : FeedItem X) : Sorted R (cs ++ [i]) (P.add R i) := by
  obtain ⟨position, item⟩ := i
  have hp : ∀ i : FeedItem X, postsOf (cs ++ [i]) = postsOf cs ++ postsOf [i] := fun i => List.filterMap_append ..
  have ha : ∀ i : FeedItem X, adsOf R (cs ++ [i]) = adsOf R cs ++ adsOf R [i] := fun i => List.filterMap_append ..
  have few := F.few
  cases item with
  | post p => exact { F with posts := by rw [hp, ← F.posts]; rfl, ads := by rw [ha, ← F.ads]; simp [Parts.add, adsOf], few := by simp [Parts.add]; omega }
  | frame f => exact { F with posts := by rw [hp, ← F.posts]; simp [Parts.add, postsOf], ads := by rw [ha, ← F.ads]; simp [Parts.add, adsOf], few := by simp [Parts.add]; omega }
  | unset => exact { F with posts := by rw [hp, ← F.posts]; simp [Parts.add, postsOf], ads := by rw [ha, ← F.ads]; simp [Parts.add, adsOf], few := by simp [Parts.add]; omega }
  | other x =>
    have e : postsOf (cs ++ [⟨position, .other x⟩]) = P.posts := by rw [hp, ← F.posts]; simp [postsOf]
    simp only [Parts.add]
    split
    · next k => exact { F with posts := e.symm, ads := by rw [ha, ← F.ads]; simp [adsOf, k], few := by simp; omega, isAd := by intro y m; rcases List.mem_append.1 m with m | m; exact F.isAd y m; simp at m; exact m ▸ k }
    next h =>
    have a : adsOf R (cs ++ [⟨position, .other x⟩]) = P.ads := by rw [ha, ← F.ads]; simp [adsOf, h]
    split
    · next k => exact { F with posts := e.symm, ads := a.symm, few := by simp; omega, who := by intro y m; rcases List.mem_append.1 m with m | m; exact F.who y m; simp at m; exact m ▸ k }
    split
    · next k => exact { F with posts := e.symm, ads := a.symm, few := by simp; omega, prompts := by intro y m; rcases List.mem_append.1 m with m | m; exact F.prompts y m; simp at m; exact m ▸ k }
    split
    · next k => exact { F with posts := e.symm, ads := a.symm, few := by simp; omega, push := by intro y m; injection m with m; exact m ▸ k }
    split
    · next k => exact { F with posts := e.symm, ads := a.symm, few := by simp; omega, survey := by intro y m; injection m with m; exact m ▸ k }
    split
    · next k => exact { F with posts := e.symm, ads := a.symm, few := by simp; omega, carousel := by intro y m; injection m with m; exact m ▸ k }
    · exact { F with posts := e.symm, ads := a.symm, few := by simp; omega }

theorem sorted_out (R : Reads X) (cs : List (FeedItem X)) : Sorted R cs (partsOf R cs) := by
  suffices ∀ (r l : List (FeedItem X)) (P : Parts X), Sorted R l P → Sorted R (l ++ r) (r.foldl (Parts.add R) P) from
    this cs [] {} ⟨rfl, rfl, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  intro r; induction r with
  | nil => intro l P F; simpa using F
  | cons i r ih => intro l P F; simpa using ih (l ++ [i]) (P.add R i) (sorted_add F i)

theorem kindsA {cs : List (FeedItem X)} (F : Sorted R cs (partsOf R cs)) (p : Nat) (plan) : Kinds R (modulesOf R cs p plan) where
  prompts := F.prompts
  who := F.who
  push := F.push
  survey := F.survey
  carousel x h := by
    simp only [modulesOf] at h
    split at h
    · exact F.carousel x h
    · cases h

/-! ### The whole text -/

/-- What the results take from outside, for a request with the setting `slot_spread`: `World` as for a request without ads, a load without page tiers and
without `even_spread`, and ads and posts whose fields have values of their types. -/
structure Request (R : Reads X) (q : Query X) (cs : List (FeedItem X)) (place key : X → Int) (l : Load) (p : Nat) (plan : Nat → List (Nat × Entry.Frame)) : Prop where
  world : World R q cs "slot_spread" p plan
  known : ∀ i ∈ cs, ∀ x, i.item = .other x → R.kind x ∈ known
  load : (R.function "UserAdLoad::for_request" [.query q]).borrow = l.val
  fair : Fair R place l (postsOf cs) (adsOf R cs)
  named : Named R key
  room : cs.length + 40 < 2 ^ 63

theorem has_modulesA {q : Query X} {cs : List (FeedItem X)} {b p plan} (W : World R q cs b p plan) {gap fs} (A : Asked R q b gap fs)
    (hp : (R.method "get" (.struct "Params" fs) [.tag "VideoCarouselPosition"]).borrow = nat p) (ps : List Entry.Post) (ads : List X) (ds : Val X) (v : Val X × Val X × Val X) (vc c : Val X) :
    Has R (modulesOf R cs p plan) (afterA ps (partsOf R cs) ads ds v vc (opt ((modulesOf R cs p plan).carousel.map .load)) q c) where
  prompts := ⟨_, rfl⟩
  who := ⟨_, rfl⟩
  carousel := ⟨_, rfl⟩
  push := ⟨_, rfl⟩
  frames := ⟨_, rfl⟩
  survey := ⟨_, rfl⟩
  query := ⟨_, q, fs, rfl, A.params, hp⟩
  small := W.small
  plan := W.planned
  fits := W.fits
  fresh := by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with h | h | h | h | h | h <;> subst h <;> rfl

/-- What `select` reports as left out. -/
def leftV (key : X → Int) (ads : List X) (gone : Nat) (B : List (Nat × Nat)) : List (Val X) := List.replicate gone blankV ++ (leftOver key ads (shownAds ads B)).map adLeft

theorem feed_length {ps : List Entry.Post} {ads : List X} {org B} (P : Plan R ps ads org B) (hp : ps.length < 2 ^ 61) : (feedV ps ads org B).length ≤ ps.length + 35 := by
  unfold feedV
  split
  · simp [numbered]
  · have := mix_length (ps := ps) (places_cut P) fun o m => (plan_inside P).2 o (List.mem_of_mem_take m)
    rw [List.length_map, List.length_zipIdx, this, List.length_take]
    have : B.length ≤ 35 := by
      cases B with
      | nil => simp
      | cons b B => have := P.room b (by simp); omega
    omega

/-- **`select` from its first statement to its last**, with ads. -/
theorem selects_ads {q : Query X} {cs : List (FeedItem X)} {l : Load} {p plan} (Q : Request R q cs place_ key l p plan) (n : Nat) (s : St X) :
    ∃ org B t, Plan R (postsOf cs) (adsOf R cs) org B ∧ seq (eval published R (n+250)) (bodyOf Src.select) (⟨[("self", selfV), ("query", .query q), ("candidates", .list (cs.map (BlenderProof.itemV R)))], "BlenderSelector", "selector"⟩ :: s) =
      .ok (.struct "SelectResult" [("selected", .list (addAll (modulesOf R cs p plan) (feedV (postsOf cs) (adsOf R cs) org B))), ("non_selected", .list (leftV key (adsOf R cs) ((postsOf cs).length - (shownPosts (postsOf cs) org B).length) B))]) (t :: s) := by
  obtain ⟨gap, fs, A, hp⟩ := Q.world.switches
  have F := sorted_out R cs
  have few := F.few
  have K : Kinds R (modulesOf R cs p plan) := kindsA F p plan
  have room := Q.room
  have h1 := splitsA R q cs Q.known (n+210) s
  rw [F.posts, F.ads] at h1 few
  have vis : chosen R q gap fs "slot_spread" = (.struct "SlotSpreadAdsBlender" [("load", l.val)], .struct "SlotSpreadAdsBlender" [("load", l.val)], .moved) := by simp [chosen, Q.load]
  obtain ⟨org, B, ds', P, -, h6⟩ := slot_blends Q.fair (partsOf R cs) q (opt ((partsOf R cs).carousel.map .load)) (opt ((modulesOf R cs p plan).carousel.map .load)) (leave (.list (cs.map (BlenderProof.itemV R))))
    (.struct "SlotSpreadAdsBlender" [("load", l.val)]) .moved s n
  have H := has_modulesA Q.world A hp (postsOf cs) (adsOf R cs) (leave (.list ds')) (.struct "SlotSpreadAdsBlender" [("load", l.val)], .struct "SlotSpreadAdsBlender" [("load", l.val)], .moved) (opt ((partsOf R cs).carousel.map .load)) (leave (.list (cs.map (BlenderProof.itemV R))))
  have isAd := F.isAd; rw [F.ads] at isAd
  have shows : ∀ v ∈ addAll (modulesOf R cs p plan) (feedV (postsOf cs) (adsOf R cs) org B), Shows R v := fun v m => by
    rcases (grows K _).mem v m with m | m
    · exact feed_shows isAd org B v m
    · exact .tidy m.1 m.2.1
  obtain ⟨t, h7⟩ := ends_with Q.named (postsOf cs) (partsOf R cs) (adsOf R cs) (leave (.list ds')) (.struct "SlotSpreadAdsBlender" [("load", l.val)], .struct "SlotSpreadAdsBlender" [("load", l.val)], .moved) (opt ((partsOf R cs).carousel.map .load)) (opt ((modulesOf R cs p plan).carousel.map .load)) q
    (leave (.list (cs.map (BlenderProof.itemV R)))) shows Q.fair.posts Q.fair.ads s (n+210)
  rw [(grows K _).filter postV fun v h => h.2.2, (grows K _).filter adV fun v h => h.2.1, feed_posts P, feed_ads P] at h7
  refine ⟨org, B, t, P, ?_⟩
  have h5 := choosesA R (partsOf R cs) (adsOf R cs) A (n+210) s (opt ((partsOf R cs).carousel.map .load)) (opt ((modulesOf R cs p plan).carousel.map .load)) (.list ((postsOf cs).map .post)) (leave (.list (cs.map (BlenderProof.itemV R)))) (postsOf cs).length
  rw [vis] at h5
  rw [select_is]
  refine (run_chain _ (not_ads_only R q A (n+210) _ s) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩).trans ?_
  refine (run_chain _ h1 ⟨_, _, rfl⟩ ⟨_, _, rfl⟩).trans ?_
  refine (run_chain _ (one_carouselA R (partsOf R cs) (adsOf R cs) q _ _ (n+210) s) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩).trans ?_
  refine (run_chain _ (countedA R _ _ _ q _ _ _ (n+210) s) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩).trans ?_
  refine (run_chain _ h5 ⟨_, _, rfl⟩ ⟨_, _, rfl⟩).trans ?_
  refine (run_chain _ h6 ⟨_, _, rfl⟩ ⟨_, _, rfl⟩).trans ?_
  refine (run_chain _ (run_insertions (n := n+218) H (by have := feed_length P Q.fair.posts; show _ + (partsOf R cs).prompts.length + 3 < _; omega)) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩).trans ?_
  exact h7

/-- What the runner reads off the report. -/
theorem left_read (key : X → Int) (ads : List X) (gone : Nat) (B : List (Nat × Nat)) :
    asLefts (leftV key ads gone B) = some (List.replicate gone .post ++ (leftOver key ads (shownAds ads B)).map .ad) := by
  unfold leftV
  generalize leftOver key ads (shownAds ads B) = rest
  have h : asLefts (rest.map (adLeft : X → Val X)) = some (rest.map .ad) := by
    induction rest with
    | nil => rfl
    | cons x l ih => rw [List.map_cons, asLefts, ih]; rfl
  induction gone with
  | zero => simpa using h
  | succ k ih => rw [List.replicate_succ, List.cons_append, asLefts, ih]; rfl

set_option maxRecDepth 8000 in
/-- **`BlenderSelector` on a request with ads and the slot-spread blender.** -/
theorem runs_with_ads {q : Query X} {cs : List (FeedItem X)} {l : Load} {p plan} (Q : Request R q cs place_ key l p plan) (n : Nat) :
    ∃ org B is, Plan R (postsOf cs) (adsOf R cs) org B ∧
      runSelector published R (n+260) q cs = .ok ⟨is, List.replicate ((postsOf cs).length - (shownPosts (postsOf cs) org B).length) .post ++ (leftOver key (adsOf R cs) (shownAds (adsOf R cs) B)).map .ad⟩ ∧
      asItems R (addAll (modulesOf R cs p plan) (feedV (postsOf cs) (adsOf R cs) org B)) = some is ∧ postsOf is = shownPosts (postsOf cs) org B ∧ adsOf R is = shownAds (adsOf R cs) B := by
  have K : Kinds R (modulesOf R cs p plan) := kindsA (sorted_out R cs) p plan
  -- The plan of `selects_ads` may depend on the stack, so the stack comes first: the frame of `Selector::run`.
  let f : Frame X := ⟨[("input_count", nat (cs.map (BlenderProof.itemV R)).length), ("stats", .tag "telemetry"), ("self", selfV), ("query", .query q), ("candidates", leave (.list (cs.map (BlenderProof.itemV R)))), ("stage", .tag "PipelineStage::Selector")], "BlenderSelector", "selector"⟩
  obtain ⟨org, B, t, P, h⟩ := selects_ads Q (n+6) [f]
  have isAd : ∀ x ∈ adsOf R cs, R.kind x = "Item::Ad" := by have := (sorted_out R cs).isAd; rwa [(sorted_out R cs).ads] at this
  have shows : ∀ v ∈ addAll (modulesOf R cs p plan) (feedV (postsOf cs) (adsOf R cs) org B), Shows R v := fun v m => by
    rcases (grows K _).mem v m with m | m
    · exact feed_shows isAd org B v m
    · exact .tidy m.1 m.2.1
  obtain ⟨is, e, posts, ads⟩ := shows_items shows
  rw [(grows K _).filter postV fun v h => h.2.2, feed_posts P] at posts
  rw [(grows K _).filter adV fun v h => h.2.1, feed_ads P] at ads
  refine ⟨org, B, is, P, ?_, e, posts, ads⟩
  have lefts := left_read key (adsOf R cs) ((postsOf cs).length - (shownPosts (postsOf cs) org B).length) B
  have made : runText (eval published R (n+260)) "BlenderSelector" "selector" Src.newBlender [] [] = .ok selfV [] := by
    simp only [Src.newBlender]
    blends [show published.function "selector" "SafeGapAdsBlender::default" = some ("safe_gap", Src.newSafeGap) from rfl, Src.newSafeGap, show published.constant "RESULT_SIZE" = some Src.resultSize from rfl, Src.resultSize,
      show published.constant "PartitionOrganicAdsBlender" = none from rfl, show published.constant "MultiRiskAdsBlender" = none from rfl, show published.constant "LeastMovementAdsBlender" = none from rfl]
    rfl
  generalize leftV key (adsOf R cs) ((postsOf cs).length - (shownPosts (postsOf cs) org B).length) B = left at h lefts
  generalize addAll (modulesOf R cs p plan) (feedV (postsOf cs) (adsOf R cs) org B) = out at h e
  have picks : runText (eval published R (n+257)) "BlenderSelector" "selector" Src.select [selfV, .query q, .list (cs.map (BlenderProof.itemV R))] [f] = .ok (.struct "SelectResult" [("selected", .list out), ("non_selected", .list left)]) [f] := by
    show inFrame ⟨[("self", selfV), ("query", .query q), ("candidates", .list (cs.map (BlenderProof.itemV R)))], "BlenderSelector", "selector"⟩ (eval published R (n+257) (.blk (bodyOf Src.select))) [f] = _
    rw [run_frame, run_eval, run_blk, run_block, h]; rfl
  have called : ∀ ev e as v s, callText (X := X) ev e as v "selector" Src.select s = (do let vs ← args ev as; runText ev (typeOf v) "selector" Src.select (v :: vs) : M X (Val X)) s := fun _ _ _ _ _ => rfl
  simp only [f] at picks
  have ran : ∃ s, runText (eval published R (n+260)) "BlenderSelector" "selector" Src.selectorRun [selfV, .query q, .list (cs.map (BlenderProof.itemV R)), .tag "PipelineStage::Selector"] [] =
      .ok (.struct "SelectResult" [("selected", .list out), ("non_selected", .list left)]) s := by
    apply Exists.intro
    simp only [Src.selectorRun]
    blends [↓called, ↓picks, leave_query, borrowFields, anyField, leave_free, fieldOf, ↓run_look_field, field, ↓run_look_addr, show outsideMethod "name" = true from by decide,
      show published.function "selector" "ComponentStats::begin" = none from rfl, show published.function "selector" "type_name_of_val" = none from rfl, show published.function "selector" "Span::current" = none from rfl,
      show published.method "telemetry" "finish_with_input" = none from rfl, show published.method "telemetry" "record" = none from rfl, show published.method "BlenderSelector" "name" = none from rfl, show published.method "BlenderSelector" "stat" = none from rfl, show published.method "BlenderSelector" "select" = some ("selector", Src.select) from rfl]
    rfl
  obtain ⟨s, ran⟩ := ran
  have : runM published R (n+260) q cs [] = .ok (.struct "SelectResult" [("selected", .list out), ("non_selected", .list left)]) s := by
    unfold runM; rw [run_bind, made]; exact ran
  unfold runSelector result
  rw [this]
  simp [asSelected, fieldOf, e, lefts]
end SlotProof
