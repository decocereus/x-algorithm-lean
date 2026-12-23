import SlotProof.Example
import SlotProof.Spoiled
import BlenderProof.Runner

/-!
# The published ads blender: what an ad costs the posts of a page

`slot_spread` is the published value of `AdsBlenderType`. `BlenderPath` runs its text and proves what happens without ads. Here is what happens with them, for **every** page and
**every** list of ads that `Request` admits, from the same text of `slot_spread_blender.rs`, `neighbours.rs`, `user_load.rs` and `util.rs`, as `BlenderSelector` calls it.

All of it is about the list that the selector returns (`r.items`). "In the list" says nothing about a screen: outer filters, the cut to 48 items, the reply itself and the app come later,
and each can take away more.

1. `comes_back`: the run ends with a list. There is no panic and no gap in the evaluator.
2. `lost_exactly`: from a page of `n ≤ 35` posts with `k` ads in the list, exactly `n + k - 35` posts are lost, or none if that is negative. So never more than `k`
   (`lost_at_most_ads`), and none without an ad in the list (`loss_needs_an_ad`).
3. `longer_page`: with more than 35 posts the rule fails. One ad then costs all posts over 35 and one more. `PhoenixCandidatePipeline` never hands over so many.
4. `feed_with_ads`: which posts stay and in which order, that an ad stands between two posts, that no ad is doubled, and what is reported as left out.
5. `neighbours_allowed`: X's own `fit` allows each ad next to both of these posts. So none of them has the verdict `HighRisk` (`never_beside_high_risk`).

`notes/SlotSpread.md` has the list of what is assumed.
-/
namespace SlotSpread
open Bridge (Rs)
open ServerProof (FeedItem Item Query)
open BlenderProof (Reads Selected runSelector published postsOf)
open BlenderProof ForYou SlotProof

variable {X : Type} {R : Reads X} {place key : X → Int} {q : Query X} {cs : List (FeedItem X)} {l : Load} {p : Nat} {plan : Nat → List (Nat × Entry.Frame)}

/-- What the list `r` that the selector returns for a page `cs` is like. `adsOf` gives the ads of a list of items and `postsOf` its posts, each with all its fields. -/
structure Blended (R : Reads X) (cs : List (FeedItem X)) (r : Selected X) : Prop where
  /-- The posts of the page in an order `all`. If no ad is in the list it has the posts as they came. If `k` are, it has the first `35 - k` of `all`. In `all`,
  which is the order before the cut and without the ads, at most `4k` places have another post than before. -/
  posts : ∃ all : List Entry.Post, all.Perm (postsOf cs) ∧ (List.range all.length).countP (fun i => all[i]? != (postsOf cs)[i]?) ≤ 4 * (adsOf R r.items).length ∧
    postsOf r.items = if adsOf R r.items = [] then postsOf cs else all.take (35 - (adsOf R r.items).length)
  /-- The ads in the list are some of those that came, in their order, none twice. -/
  ads : List.Sublist (adsOf R r.items) (adsOf R cs)
  nine : (adsOf R r.items).length ≤ 9
  /-- Among posts and ads alone, each ad has a post directly before it and one directly after it, and there are at least three posts between two ads. -/
  spaced : Spaced (r.items.filterMap (shownOf R))
  /-- And X's `fit` answers `Fit::Compatible` for the ad and each of these two posts. -/
  allowed : Allowed R (r.items.filterMap (shownOf R))
  /-- The selector reports a blank post for each post that is gone, and as many ads as are not in the list. -/
  left : ∃ others : List X, r.left = List.replicate ((postsOf cs).length - (postsOf r.items).length) .post ++ others.map .ad ∧ List.Sublist others (adsOf R cs) ∧
    others.length + (adsOf R r.items).length = (adsOf R cs).length

/-- **The run comes back with such a list.** `Request` lists what is assumed: the setting is `slot_spread`, the load of the user has neither page tiers nor `even_spread`, fields and
switches have values of their types, and the first four ads wish for places that are less than 2^31 apart. The published defaults are such a load. -/
theorem comes_back (Q : Request R q cs place key l p plan) (n : Nat) : ∃ r, runSelector published R (n+260) q cs = .ok r ∧ Blended R cs r := by
  obtain ⟨org, B, is, P, ran, e, hp, ha⟩ := runs_with_ads Q n
  have K : Kinds R (modulesOf R cs p plan) := kindsA (sorted_out R cs) p plan
  have isAd : ∀ x ∈ adsOf R cs, R.kind x = "Item::Ad" := by have := (sorted_out R cs).isAd; rwa [(sorted_out R cs).ads] at this
  have lenA := shownAds_length P
  have none_ : shownAds (adsOf R cs) B = [] ↔ B = [] := by rw [← List.length_eq_zero_iff, lenA, List.length_eq_zero_iff]
  have shows : ∀ v ∈ addAll (modulesOf R cs p plan) (feedV (postsOf cs) (adsOf R cs) org B), Shows R v := fun v m => by
    rcases (grows K _).mem v m with m | m
    · exact feed_shows isAd org B v m
    · exact .tidy m.1 m.2.1
  have together : is.filterMap (shownOf R) = pageOf (postsOf cs) (adsOf R cs) org B := by
    rw [shown_same shows e, (grows K _).filter shownIn fun v h => module_hidden h, shown_page]
  refine ⟨_, ran, ⟨arranged (postsOf cs) org, arranged_perm P, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [ha, lenA, arranged_length P]
    refine Nat.le_trans ?_ P.few
    unfold moved
    rw [(plan_inside P).1]
    refine List.countP_mono_left fun i m h => ?_
    have hi : i < org.length := by rw [(plan_inside P).1]; exact List.mem_range.1 m
    simp only [bne_iff_ne, ne_eq] at h ⊢
    intro same; apply h
    rw [arranged_at _ (plan_inside P).2 i, same]; rfl
  · dsimp only
    rw [hp, ha, lenA]; unfold shownPosts; simp only [none_]
  · dsimp only; rw [ha]; exact shownAds_sub P
  · dsimp only; rw [ha, lenA]; exact P.nine
  · rw [together]; exact P.spaced
  · rw [together]; exact P.allowed
  · refine ⟨_, ?_, leftOver_sub key _ (shownAds (adsOf R cs) B), ?_⟩
    · dsimp only; rw [hp]
    · dsimp only; rw [ha]; exact leftOver_length key (shownAds_sub P)

section
variable (Q : Request R q cs place key l p plan) {n : Nat} {r : Selected X} (ran : runSelector published R (n+260) q cs = .ok r)
include Q ran

/-- **What the list is like, for any run.** See `Blended`. -/
theorem feed_with_ads : Blended R cs r := by
  obtain ⟨r', h, b⟩ := comes_back Q n
  rw [h] at ran; injection ran with ran; exact ran ▸ b

/-- How many posts the list has: all of them if it has no ad, and else as many as fit into 35 places with the ads. -/
theorem posts_shown : (postsOf r.items).length = if adsOf R r.items = [] then (postsOf cs).length else min (postsOf cs).length (35 - (adsOf R r.items).length) := by
  obtain ⟨all, perm, -, e⟩ := (feed_with_ads Q ran).posts
  rw [e]; split
  · rfl
  · rw [List.length_take, perm.length_eq, Nat.min_comm]

/-- **Exactly `n + k - 35` posts are lost** from a page of `n ≤ 35` posts, if `k` ads are in the list. The difference is 0 if it would be negative. -/
theorem lost_exactly (page : (postsOf cs).length ≤ 35) : (postsOf cs).length - (postsOf r.items).length = (postsOf cs).length + (adsOf R r.items).length - 35 := by
  have := posts_shown Q ran
  split at this
  · next h => rw [this, h]; simp; omega
  · have := (feed_with_ads Q ran).nine; omega

/-- **Never more posts lost than ads in the list.** -/
theorem lost_at_most_ads (page : (postsOf cs).length ≤ 35) : (postsOf cs).length ≤ (postsOf r.items).length + (adsOf R r.items).length := by
  have := posts_shown Q ran
  split at this <;> omega

/-- **If a post is lost, or posts change places, an ad is in the list.** An ad that finds no place costs nothing. This holds for a page of any length. -/
theorem loss_needs_an_ad (other : postsOf r.items ≠ postsOf cs) : adsOf R r.items ≠ [] := by
  intro h
  obtain ⟨_, _, _, e⟩ := (feed_with_ads Q ran).posts
  rw [ite_eq_left h] at e; exact other e

/-- **If the posts and the ads in the list fit into 35 places together, every post stays.** -/
theorem room_for_all (room : (postsOf cs).length + (adsOf R r.items).length ≤ 35) : (postsOf r.items).Perm (postsOf cs) := by
  obtain ⟨all, perm, -, e⟩ := (feed_with_ads Q ran).posts
  rw [e]; split
  · exact .refl _
  · rw [List.take_of_length_le (by rw [perm.length_eq]; omega)]; exact perm

/-- **A longer page loses more.** With at least one ad in the list, all posts over 35 are lost and one more for each ad. So `lost_at_most_ads` is false from 36 posts on. -/
theorem longer_page (long : 35 ≤ (postsOf cs).length) (some_ : adsOf R r.items ≠ []) :
    (postsOf cs).length - (postsOf r.items).length = (postsOf cs).length - 35 + (adsOf R r.items).length ∧ (postsOf r.items).length + (adsOf R r.items).length = 35 := by
  have := posts_shown Q ran
  have := (feed_with_ads Q ran).nine
  rw [ite_eq_right some_] at *; omega

/-- **At most `4k` places of the list have another post than the page had there**, if `k` ads are in it. Places are counted among the posts alone: an ad also puts each post after it one item lower. -/
theorem places_changed : (List.range (postsOf r.items).length).countP (fun i => (postsOf r.items)[i]? != (postsOf cs)[i]?) ≤ 4 * (adsOf R r.items).length := by
  obtain ⟨all, -, few, e⟩ := (feed_with_ads Q ran).posts
  by_cases h : adsOf R r.items = []
  · rw [ite_eq_left h] at e
    rw [e, List.countP_eq_zero.2 fun i _ => by simp]; exact Nat.zero_le _
  · rw [ite_eq_right h] at e
    refine Nat.le_trans ?_ few
    have short : (postsOf r.items).length ≤ all.length := by rw [e, List.length_take]; exact Nat.min_le_right ..
    refine Nat.le_trans (List.countP_mono_left (q := fun i => all[i]? != (postsOf cs)[i]?) fun i m c => ?_) ((List.range_sublist.2 short).countP_le)
    have hi := List.mem_range.1 m
    rw [e, List.length_take] at hi
    rwa [e, List.getElem?_take_of_lt (by omega)] at c

/-- **X's own rule holds for each ad in the list.** Among posts and ads alone, `fit`, run from its text with the rules of the ad, answers `Fit::Compatible` for the post before it and for the post after it. -/
theorem neighbours_allowed : Allowed R (r.items.filterMap (shownOf R)) := (feed_with_ads Q ran).allowed

/-- **No ad stands directly next to a post with the verdict `HighRisk`**, and next to one with `MediumRisk` only if `is_bsr_high_ad` says yes to the ad. -/
theorem never_beside_high_risk {a c : List (Shown X)} {x : X} {p : Entry.Post} (h : r.items.filterMap (shownOf R) = a ++ .ad x :: c) (beside : a.getLast? = some (.post p) ∨ c.head? = some (.post p)) :
    (R.method "brand_safety_verdict" (.seen p) []).borrow ≠ .tag "BrandSafetyVerdict::HighRisk" ∧
    ((R.method "brand_safety_verdict" (.seen p) []).borrow = .tag "BrandSafetyVerdict::MediumRisk" → highAd R x = true) := by
  obtain ⟨a', p1, p2, c', rfl, rfl, h1, h2⟩ := neighbours_allowed Q ran a x c h
  rcases beside with e | e
  · simp at e; exact e ▸ h1.verdict
  · simp at e; exact e ▸ h2.verdict
end

/-- **At the published defaults nothing is assumed of the ad load**, in any world and not only in the small one. `UserAdLoad::for_request` answers `UserAdLoad::default()` unless a switch for the load is set. -/
theorem published_load (W : World R q cs "slot_spread" p plan) (kinds : ∀ i ∈ cs, ∀ x, i.item = .other x → R.kind x ∈ known)
    (load : (R.function "UserAdLoad::for_request" [.query q]).borrow = .struct "UserAdLoad" [("keep_rate", .flt (R.literal 10 1) true), ("spacing", .none), ("even_spread", .bool false), ("first_slot", .int 0 false),
      ("protect_first", .bool false), ("seed", .int 0 false), ("state", .none), ("page", .none)])
    (typed : Typed R place) (hash : Hashes R) (near : Near place (adsOf R cs)) (named : Named R key) (few : cs.length < 2 ^ 61) (n : Nat) :
    ∃ r, runSelector published R (n+260) q cs = .ok r ∧ Blended R cs r := comes_back (default_request W kinds load typed hash near named few) n

open ServerProof WiringProof PathProof SharedTimeline in
/-- The same for the selector call of the runner, in a server that has the text. -/
theorem server_with_ads {X : Type} {A : History X Built → StageProof.Trace (Query X) (FeedItem X) Built → Reads X} {n : Nat} {s : Live X} {h : History X Built}
    {h' : StageProof.Trace (Query X) (FeedItem X) Built} {q : Query X} {cs : List (FeedItem X)} {place key : X → Int} {l : Load} {p : Nat} {plan : Nat → List (Nat × Entry.Frame)}
    (Q : Request (A h h') q cs place key l p plan) :
    ∃ r, ((withBlender A (n+260) s).outerRun h).leaves.selectorRun forYou.selector q cs h' = .ok (r.items, r.left.map Left.item) [] ∧ Blended (A h h') cs r := by
  obtain ⟨r, e, b⟩ := comes_back Q n
  refine ⟨r, ?_, b⟩
  simp only [withBlender, ite_eq_left, selectorOf, e]

/-! ## Requests -/

open Small (I Thing ad)

/-- **`comes_back` is about something.** In the small world of the examples, any posts and any ads make such a request, in any order, for the published defaults and any other
setting with `slot_spread` and without `even_spread`, if the first four wishes are less than 2^31 apart. -/
theorem any_posts_and_ads {s : Small.Setting} (S : Plain s) (cs : List I) (kinds : ∀ i ∈ cs, (∃ p, i.item = .post p) ∨ ∃ x, i.item = .other x ∧ x.kind = "Ad")
    (near : Near Thing.place (adsOf (Small.reads s) cs)) (few : cs.length < 2 ^ 61) :
    ∃ r, runSelector published (Small.reads s) 260 Small.query cs = .ok r ∧ Blended (Small.reads s) cs r := comes_back (small_request S cs
      (fun i m x e => by rcases kinds i m with ⟨p, h⟩ | ⟨y, h, k⟩
                         · rw [h] at e; cases e
                         · rw [h] at e; injection e with e; subst e; show "Item::" ++ y.kind ∈ known; rw [k]; decide)
      (fun i m f e => by rcases kinds i m with ⟨p, h⟩ | ⟨y, h, k⟩ <;> rw [h] at e <;> cases e) near few) 0
/-- The same with every module and with frames. So the six steps of the selector after the blender are not left out. -/
theorem any_page {s : Small.Setting} (S : Plain s) (cs : List I) (kinds : ∀ i ∈ cs, ∀ x, i.item = .other x → (Small.reads s).kind x ∈ known) (slots : ∀ i ∈ cs, ∀ f, i.item = .frame f → f.occurrence < 2 ^ 63)
    (near : Near Thing.place (adsOf (Small.reads s) cs)) (few : cs.length < 2 ^ 61) :
    ∃ r, runSelector published (Small.reads s) 260 Small.query cs = .ok r ∧ Blended (Small.reads s) cs r := comes_back (small_request S cs kinds slots near few) 0
/-- The settings of the small world with no switch set are such a setting. `published_load` is for other worlds. -/
theorem defaults_fit : Plain {} := default_plain

open BlenderProof.Example (page posts order left ids)
open SlotProof.Example SlotProof.Changed

/-- **Nine ads take nine posts, the most that is possible.** 35 safe posts and twelve ads: nine of these are in the list, with three posts between two of them, and posts 27 to 35 are out.
The selector reports 12 items as left out: these nine and three ads. -/
theorem nine_ads_nine_posts : order (Small.run published {} (page 35 ++ twelve)) = some full ∧ left (Small.run published {} (page 35 ++ twelve)) = some 12 := nine_ads

/-- **The same nine ads cost nothing on a page of 26 posts.** -/
theorem room_for_nine : order (Small.run published {} (page 26 ++ twelve)) = some full ∧ left (Small.run published {} (page 26 ++ twelve)) = some 3 := SlotProof.Example.room_for_nine

/-- **One ad moves four posts, the most that is possible.** Posts 1 and 2 have the verdict `HighRisk`. The ad gets posts 3 and 4 as neighbours, and the list starts with post 3. -/
theorem one_ad_moves_four : let risky := fun i => if i ≤ 2 then 4 else 1
    order (Small.run published {} (page 6 risky ++ [ad 100 1])) = some [("Post", 3), ("Ad", 100), ("Post", 4), ("Post", 1), ("Post", 2), ("Post", 5), ("Post", 6)] := four_moved

/-- **36 posts and one ad: two are lost.** So the bound needs `n ≤ 35`. It is a limit of the theorem and no page of For You: `PhoenixCandidatePipeline`, the one source of its posts,
hands over at most 35. -/
theorem thirty_six : order (Small.run published {} (page 36 ++ [ad 100 1])) = some (posts 1 1 ++ ("Ad", 100) :: posts 2 34) ∧ left (Small.run published {} (page 36 ++ [ad 100 1])) = some 2 := one_too_many

/-- **An ad that finds no place costs nothing**, on a page of 36 posts too. It avoids the author of all posts, and is itself the one item that is left out. -/
theorem no_place_no_loss : order (Small.run published {} (bySeven ++ [avoids])) = some (posts 1 36) ∧ left (Small.run published {} (bySeven ++ [avoids])) = some 1 := not_placed

/-- **Two ads on five posts, and a post that only one of them may stand next to.** Post 5 has the verdict `MediumRisk`. Ad 100 has the risk level `BsrHigh`, so it could. Ad 101 has the normal one, and does not. -/
theorem kept_apart : let last := fun i => if i = 5 then 3 else 1
    order (Small.run published {} (page 5 last ++ [ad 100 1 "BsrHigh", ad 101 4])) = some (posts 1 1 ++ ("Ad", 100) :: posts 2 2 ++ posts 5 5 ++ posts 4 4 ++ ("Ad", 101) :: posts 3 3) := SlotProof.Example.kept_apart
/-- With one check of `pick` gone, ad 101 stands next to post 5. This breaks `neighbours_allowed` and no other result. -/
theorem without_the_check : let last := fun i => if i = 5 then 3 else 1
    order (Small.run (with_ "pick" twice) {} (page 5 last ++ [ad 100 1 "BsrHigh", ad 101 4])) = some (posts 1 1 ++ ("Ad", 100) :: posts 2 3 ++ posts 5 5 ++ ("Ad", 101) :: posts 4 4) := not_apart

/-- **Changed texts break the results.** In turn: a list that is cut one place earlier loses two posts to one ad. If the list is also cut when no ad was placed, a post is lost to
no ad. An ad in front of its slot starts the list. Slots two places apart leave two posts between ads. And a post that is written over another one is not exchanged with it: post 1 is gone from a page that has room. -/
theorem changed_texts :
    left (Small.run (with_ "blend" cutEarly) {} (page 35 ++ [ad 100 1])) = some 2 ∧
    order (Small.run (with_ "blend" cutAlways) {} (bySeven ++ [avoids])) = some (posts 1 35) ∧
    order (Small.run (with_ "blend" adFirst) {} (page 6 ++ [ad 100 1])) = some (("Ad", 100) :: posts 1 6) ∧
    order (Small.run (with_ "spread_slots" tight) {} (page 9 ++ [ad 100 1, ad 101 4])) = some (posts 1 1 ++ ("Ad", 100) :: posts 2 3 ++ ("Ad", 101) :: posts 4 9) ∧
    ids (Small.run (with_ "assign" copied) {} (page 6 (fun i => if i ≤ 2 then 4 else 1) ++ [ad 100 1])) = some [3, 4, 2, 5, 6] :=
  ⟨cut_early.2, cut_always, ad_first, two_apart, post_gone⟩
end SlotSpread
