import BlenderProof.Answered
import BlenderProof.Changed
import BlenderProof.Copies
import BlenderProof.NoAdsRun
import BlenderProof.Reach

/-!
# `BlenderSelector`: from the posts, ads and modules that reach it to the feed

`home-mixer/selectors/blender_selector.rs` puts the For You feed together. Its text, the texts of the six ads blenders and of all that they
call in the release are in `BlenderProof/Source*.lean`, byte for byte. `runSelector published` evaluates them. An owned value moves as it does
in Rust, so a post that is moved away is gone, and a look at a post is no post.

1. `posts_conserved`: no text of any kind can make, copy or change a post in this evaluator. `no_copy_in_the_text` says what is special about this text.
2. `insertions`: where the six inserted kinds go, for any blended feed, from their texts.
3. `selector_gives_no_new_post`, `answered`: the runner of For You and the shared timeline need no assumption about the selector but its text.
4. `without_ads`: with no ad in the request the text always comes back, with every post, in the same order, for any setting and any number of posts.
5. Requests that the kernel runs, for every setting. Among them pages of 35 posts, the most that Phoenix hands over, that lose a post to an ad.

But for `without_ads`, the results are for runs that come back. The selector ends before the outer `AdAdjacentServedFilter` and before the cut to
`FOR_YOU_MAX_RESULT_SIZE`, so nothing here says what these do. `notes/BlenderPath.md` has the list of what is assumed.
-/
namespace BlenderPath
open BlenderProof
open Bridge (Rs)

section
open BlenderProof ServerProof WiringProof PathProof ForYou
open BlenderProof (Val Reads Modules Has holding addAll postV eval seq runSelector postsOf)

variable {X : Type}

/-! ## 1. The posts -/

/-- **A post is in the selected feed at most as often as it reached the selector, with all its fields.** This holds for any texts, not only the
published ones, any setting, any ads, any brand-safety verdicts, any plan for the frames and any fuel. So it does not depend on which blender
runs. It says nothing about the order.

It is a fact about the evaluator, which stops when a text builds or edits a post. Rust has no such rule: `ScoredPost` is `Clone`. For Rust it says something
as far as the evaluator reads the published text right, which `no_copy_in_the_text`, `without_ads` and the comparison with compiled Rust support. -/
theorem posts_conserved {T : Texts} {R : Reads X} {n : Nat} {q : Query X} {cs : List (FeedItem X)} {r : Selected X} (ran : runSelector T R n q cs = .ok r) (p : Entry.Post) :
    (postsOf r.items).count p ≤ (postsOf cs).count p := runSelector_count ran p

/-- Each selected post is the post of an item that reached the selector. The position may be another one. -/
theorem posts_from_input {T : Texts} {R : Reads X} {n : Nat} {q : Query X} {cs : List (FeedItem X)} {r : Selected X} (ran : runSelector T R n q cs = .ok r)
    {x : FeedItem X} (m : x ∈ r.items) {p : Entry.Post} (hx : x.item = .post p) : ∃ y ∈ cs, y.item = .post p := runSelector_mem ran m hx

/-- **All places where the published texts copy a value or build a post.** The ads are cloned, `least_movement` copies lists of places, and `build_non_selected` makes blank
posts for its count. No text copies a post of the feed or writes to a field that a post has. The kernel checks the list, a person has to see what each value is. -/
theorem no_copy_in_the_text : allPlaces.filter (fun p => match p.2 with | .copy .. | .post .. => true | _ => false) =
      [("select", .copy "clone" "ads"), ("build_non_selected", .post "ScoredPost::default"), ("match_pairs", .copy "to_vec" "assigned"), ("best_choice", .copy "copied" "rest_sets"),
       ("best_choice", .copy "copied" "compatible"), ("choice", .copy "copied" "rest"), ("choice", .copy "clone" "fill"), ("choice", .copy "copied" "rest"), ("choice", .copy "copied" "beyond"),
       ("choice", .copy "to_vec" "rest"), ("choice", .copy "extend_from_slice" "sequence"), ("choice", .copy "to_vec" "beyond"), ("nearest_to", .copy "copied" "positions")] ∧
    (∀ p ∈ allPlaces, ∀ e, p.2 = .fill e → e ∈ [.path "None", .int 0 "", .bool true, .bool false]) ∧
    (∀ p ∈ allPlaces, ∀ f, p.2 = .write f → f ∈ ["position", "safe", "low", "medium", "bsr_low", "handle", "keyword", "pool"]) := BlenderProof.all_places

/-! ## 2. The insertions -/

/-- **The six calls of `select` after the ads are in, on any blended feed `vs`.** Their text leaves `addAll m vs`:

* all prompts in front, in their order, each with position 0;
* the first Who to Follow module before place 5, with position 6;
* the carousel before place `p - 1`, with position `p`, the switch `VideoCarouselPosition`;
* the pushed post in front of all that, with position 0;
* the frames where `frames::plan` says, each with its own place as position;
* the survey before place 11, with position 12.

A shorter feed gets them at its end. `Has` says that the variables of `select` hold these modules. -/
theorem insertions {R : Reads X} {m : Modules X} {rest : List (String × Val X)} {vs : List (Val X)} {type : String} {below : St X} {n : Nat} (H : Has R m rest)
    (room : vs.length + m.prompts.length + 3 < 2 ^ 63) :
    seq (eval published R (n+32)) BlenderProof.insertions (holding rest type below vs) = .ok .unit (holding rest type below (addAll m vs)) := run_insertions H room

/-- **The six calls stand in `select`** after eleven statements, the last of which hands over the drops of the ads blender, and before the last four. -/
theorem insertions_in_select : bodyOf Src.select = chain (statements 0 11 (bodyOf Src.select)) (chain BlenderProof.insertions (statements 17 4 (bodyOf Src.select))) :=
  BlenderProof.insertions_in_select

/-- **They move no post and rewrite no position.** The posts of the result are those of `vs`, in the same order. And `vs` itself is in the
result, item by item with the old positions, so after an insertion the `position` of a post is in general not its place. -/
theorem insertions_keep_order (m : Modules X) (vs : List (Val X)) : (addAll m vs).filterMap postV = vs.filterMap postV ∧ List.Sublist vs (addAll m vs) := addAll_same m vs

/-! ## 3. In the runner -/

/-- **What `SharedTimeline.Passes` assumes of the selector of For You follows from its text.** `FromText s` says that the selector call of the
runner gives what the text gives, for some outside world and fuel. -/
theorem selector_gives_no_new_post {s : Live X} (S : FromText s) {h : History X Built} {q : Query X} {cs : List (FeedItem X)} {h' : StageProof.Trace (Query X) (FeedItem X) Built}
    {r : List (FeedItem X) × List (FeedItem X)} {t : StageProof.Trace (Query X) (FeedItem X) Built} (ran : (s.outerRun h).leaves.selectorRun forYou.selector q cs h' = .ok r t) :
    ∀ x ∈ r.1, ∀ p, x.item = .post p → ∃ y ∈ cs, y.item = .post p := selected_posts S ran

/-- **Any server can have the text as its selector**, and then has `FromText`. A panic of the text is a panic of the request. -/
theorem text_fits (R : History X Built → StageProof.Trace (Query X) (FeedItem X) Built → Reads X) (n : Nat) (s : Live X) : FromText (withBlender R n s) ∧ (s.Sound → (withBlender R n s).Sound) :=
  ⟨blender_in, blender_sound⟩

/-- A post is selected at most as often as it reached the selector, in the runner too. -/
theorem selected_at_most {s : Live X} (S : FromText s) {h : History X Built} {q : Query X} {cs : List (FeedItem X)} {h' : StageProof.Trace (Query X) (FeedItem X) Built}
    {r : List (FeedItem X) × List (FeedItem X)} {t : StageProof.Trace (Query X) (FeedItem X) Built} (ran : (s.outerRun h).leaves.selectorRun forYou.selector q cs h' = .ok r t)
    (p : Entry.Post) : (postsOf r.1).count p ≤ (postsOf cs).count p := selected_count S ran p

section
open HandlerProof SharedTimeline
open ServerProof (V Feed requestV statusV tweets)
open OutputProof (run askedOf)
open OutputProof.Linked (Held Rest settled)
open ReplyProof (Pair)

variable {A : Type} {U : Rest A} {K : History (Held A) Built → Knobs A} {s : Site (Held A)}
  {R : History (Held A) Built → StageProof.Trace (Query (Held A)) (FeedItem (Held A)) Built → Reads (Held A)} {n : Nat}

/-- **This server meets every assumption of `answered`**, for any other components that treat posts, ids and the cell as this release does. -/
theorem blends_met (enable : ∀ h q, (s.outer h).on scoredPosts q = !s.ads.only q)
    (thunder : ∀ h k q, k.type = "ThunderSource" → (s.inner h).on k q = !(askedIn q).cached)
    (reader : ∀ h k q, k.type = "FollowingRepliedUsersHydrator" → (s.inner h).on k q = (pairOf U (K h)).reads q)
    (late : ∀ h, ∀ k ∈ phoenix.post, k.type ≠ "FollowingRepliedUsersHydrator" → ∀ q cs o,
      ((((s.inner h).hydrator k).comp.apply q cs o).map fun c => ((pairOf U (K h)).shown c, (pairOf U (K h)).seen c)) =
        cs.map fun c => ((pairOf U (K h)).shown c, (pairOf U (K h)).seen c))
    (lateFilters : ∀ h, ∀ k ∈ phoenix.postFilters, ∀ q cs, ∀ c ∈ ((s.inner h).filter k q cs).1, c ∈ cs)
    (outerQuery : ∀ h k q r, (((s.outer h).query k).update q r).hidden.inNetworkReplies = q.hidden.inNetworkReplies)
    (innerQuery : ∀ h k q r, (((s.inner h).query k).update q r).hidden.inNetworkReplies = q.hidden.inNetworkReplies)
    (others : ∀ h k q items, k ≠ scoredPosts → (s.outer h).source k q = some items → ∀ x ∈ items, ∀ p, x.item ≠ .post p)
    (filters : ∀ h, ∀ k ∈ forYou.filters ++ forYou.postFilters, ∀ q cs,
      ∀ x ∈ ((s.outer h).filter k q cs).1, ∀ p, x.item = .post p → ∃ y ∈ cs, y.item = .post p) :
    let s' := withBlender R n (serverOf U K s)
    liveLinked U s' = s' ∧ (liveLinked U s').Sound ∧ Pair.InPhoenix (fun h => pairOf U (K h)) (liveLinked U s') ∧ Quiet s' ∧ Passes s' ∧ FromText s' := by
  have m := server_met enable thunder reader late lateFilters
  have z := server_quiet (U := U) (K := K) (s := s) outerQuery innerQuery
  exact ⟨rfl, blender_sound m.1, m.2, ⟨z.outer, z.inner⟩, server_blends others filters, blender_in⟩

/-- **`SharedTimeline.answered` with no assumption on the selector but its text.** `others`, `answers` and `filters` are the rest of `Passes`.
What that theorem says of the encoding and layout of the timeline is not repeated here. -/
theorem answered (U : Rest A) (K : History (Held A) Built → Knobs A) (s : Live (Held A)) (d : (liveLinked U s).Sound)
    (J : Pair.InPhoenix (fun h => pairOf U (K h)) (liveLinked U s)) (z : Quiet s) (S : FromText s)
    (others : ∀ h (ks : List Built) q h' rs ran, (s.outerRun h).fetches.join (ks.map (StageProof.sourceCall q)) h' = .ok rs ran →
      ∀ (i : Nat) k items, ks[i]? = some k → k ≠ scoredPosts → rs[i]? = some (some items) → ∀ x ∈ items, ∀ p, x.item ≠ .post p)
    (answers : ∀ h (ks : List Built) q h' rs ran, (s.outerRun h).fetches.join (ks.map (StageProof.sourceCall q)) h' = .ok rs ran → rs.length = ks.length)
    (filters : ∀ h, ∀ k ∈ forYou.filters ++ forYou.postFilters, ∀ q cs st h' r t, (s.outerRun h).leaves.filterRun k q cs st h' = .ok r t →
      ∀ x ∈ r.1, ∀ p, x.item = .post p → ∃ y ∈ cs, y.item = .post p)
    (e : Method) (urt : e = .urt ∨ e = .urtDebug)
    (n : Nat) (meta_ : Held A) (p : Option Entry.ProtoQuery) (os : List (String × String)) {h t : History (Held A) Built} {v : V (Held A)} {outs : List (V (Held A))}
    (done : settled U h (ServerProof.run ((liveLinked U s).server.world (n + 6)) e.text [(liveLinked U s).server.server, requestV meta_ p (e.given os)] h) =
      .ok (v, outs) t) :
    (∃ err, v = .err (statusV err) ∧ ServerProof.Refused p err t) ∨
    ∃ q f h₁ t₁ T, (liveLinked U s).server.feed q h₁ = .ok f t₁ ∧
      run (U.outside (h ++ t)).timelineFile OutputProof.Src.makeUrtTimeline ((askedOf (liveLinked U s).server q).args (f.items.map U.reads.placed)) = .ok T ∧
      ((q.userId ∈ Entry.testUsers ∧ f.items = []) ∨
        q.userId ∉ Entry.testUsers ∧ ∃ u r, (liveLinked U s).ForYouDid h₁ q u r ∧ tweets f.items = tweets r.selected ∧ Accounts U K s h₁ r.query f) := by
  rcases SharedTimeline.from_request U K s d J z (BlenderProof.passes S others answers filters) e urt n meta_ p os done with a | ⟨q, f, h₁, t₁, T, fed, ran, -, posts, -⟩
  · exact .inl a
  · refine .inr ⟨q, f, h₁, t₁, T, fed, ran, ?_⟩
    rcases posts with a | ⟨user, u, r, did, same, src⟩
    · exact .inl a
    · exact .inr ⟨user, u, r, did, same, SharedTimeline.accounts src⟩
end

end

/-! ## 4. Without an ad -/

section
open BlenderProof ServerProof WiringProof PathProof ForYou
open BlenderProof (Val Reads addAll runSelector postsOf World modulesOf known numbered asItems)
variable {X : Type} {R : Reads X} {q : Query X} {cs : List (FeedItem X)} {b : String} {p : Nat} {plan : Nat → List (Nat × Entry.Frame)}

/-- **A request without ads loses no post and moves none.** The text of `BlenderSelector` comes back, for any value `b` of `AdsBlenderType` and any number of posts, also
more than 35. The feed has the posts in the order in which they reached the selector, each numbered with its place among the posts, and the modules at the places of
`insertions`. Nothing is reported as left out. `World` says that the switches have values of their types, that the timeline is not for ads only and that `frames::plan`
gives slots and frames. Every item is of a kind that the text knows, and none is an ad. -/
theorem without_ads (W : World R q cs b p plan) (kinds : ∀ i ∈ cs, ∀ x, i.item = .other x → R.kind x ∈ known ∧ R.kind x ≠ "Item::Ad") (room : cs.length + 3 < 2 ^ 63) (n : Nat) :
    ∃ is, runSelector published R (n+80) q cs = .ok ⟨is, []⟩ ∧ asItems R (addAll (modulesOf R cs p plan) (numbered (postsOf cs))) = some is ∧ postsOf is = postsOf cs :=
  BlenderProof.runs_without_ads R W kinds room n

/-- **If a post is lost or posts change places, an ad was in the request.** It need not be in the feed: see `safe_gap_loses_for_nothing`. -/
theorem change_needs_ad (W : World R q cs b p plan) (kinds : ∀ i ∈ cs, ∀ x, i.item = .other x → R.kind x ∈ known) (room : cs.length + 3 < 2 ^ 63) {n : Nat} {r : Selected X}
    (ran : runSelector published R (n+80) q cs = .ok r) (other : postsOf r.items ≠ postsOf cs ∨ r.left ≠ []) : ∃ i ∈ cs, ∃ x, i.item = .other x ∧ R.kind x = "Item::Ad" :=
  BlenderProof.change_needs_ad R W kinds room ran other

/-- `without_ads` is about something: any list of posts, with any setting, in the small world of the examples. -/
theorem any_posts (blender : String) (ps : List Entry.Post) (few : ps.length + 3 < 2 ^ 63) :
    ∃ is, runSelector published (Small.reads { blender }) 80 Small.query (ps.map fun p => ⟨0, .post p⟩) = .ok ⟨is, []⟩ ∧ postsOf is = ps := BlenderProof.small_posts blender ps few

/-- The same for the selector call of the runner, in a server that has the text. -/
theorem server_without_ads {A : History X Built → StageProof.Trace (Query X) (FeedItem X) Built → Reads X} {n : Nat} {s : Live X} {h : History X Built} {h' : StageProof.Trace (Query X) (FeedItem X) Built}
    (W : World (A h h') q cs b p plan) (kinds : ∀ i ∈ cs, ∀ x, i.item = .other x → (A h h').kind x ∈ known ∧ (A h h').kind x ≠ "Item::Ad") (room : cs.length + 3 < 2 ^ 63) :
    ∃ is, ((withBlender A (n+80) s).outerRun h).leaves.selectorRun forYou.selector q cs h' = .ok (is, []) [] ∧ postsOf is = postsOf cs := BlenderProof.server_without_ads W kinds room
end

/-! ## 5. Requests, and what does not hold -/

open BlenderProof.Example (feed more ids order shown forges)
open Small (post other ad)

/-- **The published setting, with everything.** Nine posts, three ads and one of each module. `position` is not the place in the feed: three items say
0, post 2 says 2 at place 5, and Who to Follow says 6 at place 7. The carousel is gone, since there is Who to Follow. -/
theorem published_feed : shown (Small.run published {} feed) = some ([(0, "PushToHome", 3), (0, "Prompt", 2), (2, "/f", 2), (0, "Post", 1), (1, "Ad", 100), (2, "Post", 2),
    (3, "Post", 3), (6, "WhoToFollow", 1), (4, "Post", 4), (5, "Ad", 101), (6, "Post", 5), (12, "FeedSurvey", 5), (7, "Post", 6), (8, "Post", 7), (9, "Post", 8), (10, "Post", 9)], 1) :=
  BlenderProof.Example.slot_spread

/-- **The other settings on the same feed.** Each gives the nine posts, and four of them in another order. An unknown name is `partition_organic_low_risk`. -/
theorem other_settings : let posts (blender : String) := ids (Small.run published { blender } feed)
    posts "safe_gap" = some [1, 2, 3, 4, 5, 6, 7, 8, 9] ∧ posts "partition_organic_low_risk" = some [1, 2, 4, 9, 5, 6, 3, 7, 8] ∧
    posts "an unknown name" = some [1, 2, 4, 9, 5, 6, 3, 7, 8] ∧ posts "multi_risk" = some [1, 2, 4, 5, 7, 8, 6, 9, 3] ∧
    posts "least_movement" = some [1, 2, 3, 5, 6, 7, 4, 9, 8] ∧ posts "time_gap" = some [1, 2, 4, 5, 6, 9, 3, 7, 8] :=
  ⟨BlenderProof.Example.safe_gap_order, BlenderProof.Example.partition_order, BlenderProof.Example.unknown_setting_order, BlenderProof.Example.multi_risk_order, BlenderProof.Example.least_movement_order, BlenderProof.Example.time_gap_order⟩

/-- **A timeline for ads only** has the ads and nothing else. The nine posts are counted as left out, the modules are not. -/
theorem ads_only : shown (Small.run published { adsOnly := true } feed) = some ([(0, "Ad", 100), (1, "Ad", 101), (2, "Ad", 102)], 9) := BlenderProof.Example.ads_only

/-- Of two Who to Follow modules the first is used, of two pushed posts, surveys or carousels the last. -/
theorem one_of_each : order (Small.run published {} [post 1, other "WhoToFollow" 1, other "WhoToFollow" 2, other "PushToHome" 3, other "PushToHome" 4, other "FeedSurvey" 5, other "FeedSurvey" 6]) =
      some [("PushToHome", 4), ("Post", 1), ("WhoToFollow", 1), ("FeedSurvey", 6)] ∧
    order (Small.run published {} [post 1, other "VideoCarousel" 1, other "VideoCarousel" 2]) = some [("Post", 1), ("VideoCarousel", 2)] := BlenderProof.Example.one_of_each

open Changed in
/-- **A changed text that makes a post, or copies each, gives no feed.** The evaluator refuses it, so `posts_conserved` is about what the evaluator
can follow. Another changed text loses a post, which `posts_conserved` allows. -/
theorem changed_posts : forges (Small.run (with_ "insert_feed_survey" newPost) {} feed) = true ∧ order (Small.run (with_ "partition_feed_items" cloneTwice) {} feed) = none ∧
    ids (Small.run (with_ "insert_who_to_follow" whoInstead) {} feed) = some [1, 2, 3, 5, 6, 7, 8, 9] := ⟨BlenderProof.Example.no_new_post.1, BlenderProof.Example.no_new_post.2, BlenderProof.Example.lost_posts.2.1⟩

open Changed in
/-- **Four changed insertions give another feed**: Who to Follow at the front, the carousel next to it, the prompts reversed, and a frame that does
not count the frames before it. -/
theorem changed_insertions : let r := order (Small.run published {} more)
    order (Small.run (with_ "insert_who_to_follow" whoFirst) {} more) ≠ r ∧ order (Small.run (with_ "drop_carousel_if_who_to_follow_present" keepCarousel) {} more) ≠ r ∧
    order (Small.run (with_ "insert_prompts" promptsReversed) {} more) ≠ r ∧ order (Small.run (with_ "insert_planned_frames" framesDrift) {} more) ≠ r := BlenderProof.Example.changes_show.2

/-- **The order of the posts can change, with the published setting too.** Post 3 comes before post 2, which has a high brand-safety risk, since the
ad may not stand next to post 2. -/
theorem order_can_change : let page := [Small.post 1, Small.post 2 4, Small.post 3, Small.post 4, Small.post 5, Small.post 6, Small.ad 100 1]
    BlenderProof.Example.order (Small.run published {} page) = some [("Post", 1), ("Ad", 100), ("Post", 3), ("Post", 2), ("Post", 4), ("Post", 5), ("Post", 6)] := BlenderProof.Example.order_with_ad.1

/-- **Posts can be left out**, in favour of an ad. See `BlenderProof.Example.all_without_ads`. These are 36 posts, one more than Phoenix hands over, so one of the two that the
selector counts as left out here is there only because of that. `ad_costs_a_post` has 35. -/
theorem posts_can_go : BlenderProof.Example.left (Small.run published {} ((List.range 36).map (fun i => Small.post (i+1)) ++ [Small.ad 100 1])) = some 2 := BlenderProof.Example.cut_with_ads.2

/-! ### Pages that Phoenix can hand over

`PhoenixCandidatePipeline` ends its list at 35 posts. `page n` has the posts 1 to `n`, all safe if nothing else is said. `Small.run published {}` has the published values of
the switches. `checks/BlenderPath.py` runs each of these requests in compiled Rust with no switch set. -/

open BlenderProof.Example (page posts left)

/-- **One ad takes the place of post 35.** The same page without the ad keeps it. The feed ends at 35 items in both. -/
theorem ad_costs_a_post : order (Small.run published {} (page 35)) = some (posts 1 35) ∧ left (Small.run published {} (page 35)) = some 0 ∧
    order (Small.run published {} (page 35 ++ [ad 100 1])) = some (posts 1 1 ++ ("Ad", 100) :: posts 2 34) ∧ left (Small.run published {} (page 35 ++ [ad 100 1])) = some 1 :=
  BlenderProof.Example.last_post

/-- **One ad moves a post and costs another its place.** Post 2 has the verdict `HighRisk`, so post 3 goes next to the ad in its place, and post 35 is out. -/
theorem ad_moves_and_costs : let risky := fun i => if i = 2 then 4 else 1
    order (Small.run published {} (page 35 risky)) = some (posts 1 35) ∧
    order (Small.run published {} (page 35 risky ++ [ad 100 1])) = some (posts 1 1 ++ ("Ad", 100) :: posts 3 3 ++ posts 2 2 ++ posts 4 34) := BlenderProof.Example.moved_and_lost

/-- **The post that an ad excludes can be the second in rank.** Only posts 1 and 35 may stand next to the ad. Post 35 is moved up to it, and post 2, which has the verdict
`MediumRisk` as all between, is out. -/
theorem ad_costs_the_second_post : let risky := fun i => if i = 1 ∨ i = 35 then 1 else 3
    order (Small.run published {} (page 35 risky)) = some (posts 1 35) ∧
    order (Small.run published {} (page 35 risky ++ [ad 100 1])) = some (posts 1 1 ++ ("Ad", 100) :: posts 35 35 ++ posts 3 34) ∧
    left (Small.run published {} (page 35 risky ++ [ad 100 1])) = some 1 := BlenderProof.Example.second_post

/-- **An ad in the request is not enough**, with the published setting: here it finds no place, and all 35 posts stay. Nor is an ad in the feed: 34 posts have room for one. -/
theorem ad_costs_nothing : order (Small.run published {} (page 35 (fun _ => 4) ++ [ad 100 1])) = some (posts 1 35) ∧
    order (Small.run published {} (page 34 ++ [ad 100 1])) = some (posts 1 1 ++ ("Ad", 100) :: posts 2 34) := ⟨BlenderProof.Example.no_place.1, BlenderProof.Example.room.1⟩

/-- **With `safe_gap` an ad can cost a post although no ad is in the feed.** This is not the published setting. -/
theorem safe_gap_loses_for_nothing : order (Small.run published { blender := "safe_gap" } (page 35 ++ [ad 100 34])) = some (posts 1 34) ∧
    left (Small.run published { blender := "safe_gap" } (page 35 ++ [ad 100 34])) = some 2 ∧ order (Small.run published { blender := "safe_gap" } (page 35)) = some (posts 1 35) :=
  BlenderProof.Example.lost_for_nothing

/-- **35 is not the length of the feed.** The modules go in after that cut: 40 items leave the selector here, 34 of them posts. -/
theorem more_than_35 : let r := Small.run published {} (page 35 ++ [ad 100 1, other "Prompt" 2, other "PushToHome" 3, Small.frame "/f" 2, other "WhoToFollow" 1, other "FeedSurvey" 5])
    (order r).map List.length = some 40 ∧ (ids r).map List.length = some 34 := BlenderProof.Example.modules_after_cut

/-- **Wished places that are too far apart.** `compute_spacing` subtracts two `i32`. Between -1 and 2147483647 the difference is no `i32`. The evaluator does not follow that run,
and compiled Rust panics if it checks for overflow. One less, and the run comes back. -/
theorem too_far_apart : BlenderProof.Example.unfollowed (Small.run published {} (page 6 ++ [ad 100 (-1), ad 101 2147483647])) = true ∧
    order (Small.run published {} (page 6 ++ [ad 100 0, ad 101 2147483647])) = some (posts 1 1 ++ ("Ad", 100) :: posts 2 6) := BlenderProof.Example.too_far_apart

end BlenderPath
