import LoadProof.Finished
import LoadProof.Runs

/-!
**What ads cost the posts of one For You request, from Phoenix to the response, with the load that the published code gives.**

`SlotSpread` counts for the selector: of `n ≤ 35` posts, `n + k - 35` are lost if `k` ads are placed. It assumes the answer of `UserAdLoad::for_request`, and it is about a page that is given. This file closes both.

1. **The load.** The text of `for_request` and of what it calls is run, on the declared defaults of `param.rs`. At these it answers `UserAdLoad::default()` (`default_load`).
2. **The page.** It is the one that `OuterComposition.Flow` has for this request: what the first two filters left of the items of all sources. It has at most 35 posts, by the size of Phoenix (`request_count`).
3. **The rest of the way.** The third filter and the cut at 48 come after the selector. `Account` says what each step takes.

The names are `phoenix` for the items of `ScoredPostsSource`, `cs` for those of all sources, `out` for the choice of the selector, and `shown` for the items of the response. *Chosen* ads are in `out`, *shown* ads in `shown`.
**Shown means in the response.** What the app does with it is not known here. *Load* means the setting `UserAdLoad`, which says how many of the planned places for ads stay. It is not the number of ads.

What is assumed is in `Settled`, and in the premises of `OuterComposition.request_to_response`. Among them are the values of the switches: that a switch which nobody sets answers its declared default is said of
`xai_feature_switches`, which is not published. Which switches X has set is not known.
-/
namespace AdLoadPath
open LoadProof
open ServerProof (V FeedItem Query History requestV statusV)
open HandlerProof WiringProof PathProof
open StageProof (Trace)
open BlenderProof (Reads Selected Val runSelector postsOf)
open SlotProof (adsOf defaultLoad)
open OuterFilter (early late)
open OuterComposition
open OutputProof.Linked (Held Rest)
open ReplyProof (Pair)
open SharedTimeline (Knobs Quiet pairOf liveLinked)
open ForYou

/-! ## 1. The load of a request -/

section
variable {X : Type} {R : Reads X} {q : Query X} {fs : List (String × Val X)} {a : Asking}

/-- **What `UserAdLoad::for_request` answers, from its text**, for any values of its twelve switches and any viewer. `Asking.load` writes the answer out. Left out are requests with page tiers: these have
`AdsPageScoreKeepPct` or `AdsPageScoreSpacing` set, and the value model `weighted`. -/
theorem load_from_text (S : Says R q fs a) (none_ : a.NoTiers) : loadOf R q = .ok (a.load R).val := LoadProof.load_from_text S none_

/-- **With the declared defaults it is `UserAdLoad::default()`**: every slot is kept, the spacing is not changed, and the first ad does not wait. This holds for each viewer, page and `request_type`. `SlotSpread.published_load`
assumes it. -/
theorem default_load (P : Published R q fs) : loadOf R q = .ok (defaultLoad R).val := LoadProof.default_load P

/-- **For a Premium or Premium+ viewer the answer is the default load whatever the switches say**, if there are no page tiers. So at the declared defaults the subscription does not change this setting. Which ads the ad server
sends to such a viewer is outside of this, and so are switches that are set by subscription. -/
theorem premium_load (S : Says R q fs a) (none_ : a.NoTiers) (h : a.premium = true) : loadOf R q = .ok (defaultLoad R).val := LoadProof.premium_load S none_ h

/-- **For a request of another type than For You the answer is the default load** whatever the switches say. This matters for Ranked Following, which has this selector too. Following has a selector of its own, which never
calls `for_request`. -/
theorem other_timelines (S : Says R q fs a) (h : a.type ≠ .forYou) : loadOf R q = .ok (defaultLoad R).val := LoadProof.other_timelines S h

/-- **Other loads that `SlotSpread` covers.** If there are no page tiers and `AdsUserLoadEvenSpread` is off, the load is one of these, so `account` holds with these switches set as well. The bounds on the two lists keep a
`usize` from overflowing. -/
theorem fair_load (S : Says R q fs a) (none_ : a.NoTiers) (even : a.even = false) (gaps : ∀ n ∈ a.stateSpacing, n < 2 ^ 62) (firsts : ∀ n ∈ a.stateFirst, n < 2 ^ 62) :
    ∃ l : SlotProof.Load, loadOf R q = .ok l.val ∧ l.even = false ∧ (∀ g, l.spacing = some g → g < 2 ^ 62) ∧ l.first < 2 ^ 62 := LoadProof.fair_load S none_ even gaps firsts

/-- **No timeline is for ads only**, at the declared defaults. -/
theorem not_ads_only (P : Published R q fs) : adsOnlyOf R q = .ok (.bool false) := LoadProof.not_ads_only P

/-- **The request of `SlotSpread`, with its load derived.** `Linked` says that the blender gets what the two texts answer, and any world can have them (`any_world`). -/
theorem selector_request {cs : List (FeedItem X)} {place key : X → Int} {plan : Nat → List (Nat × Entry.Frame)} (P : Published R q fs) (L : Linked R q) (G : Page R cs place key plan)
    (kinds : ∀ i ∈ cs, ∀ x, i.item = .other x → R.kind x ∈ BlenderProof.known) : SlotProof.Request R q cs place key (defaultLoad R) 6 plan := published_request P L G kinds

theorem any_world (S : Says R q fs a) (none_ : a.NoTiers) {on : Bool} {ids : List Nat} {user : Nat} (h2 : asks R fs "EnableAdsOnlyTimeline" = .bool on) (h3 : asks R fs "AdsOnlyTimelineViewerIds" = BlenderProof.nats ids)
    (h4 : (R.field (.query q) "user_id").borrow = BlenderProof.nat user) : Linked (withLoad R) q := with_load_linked S none_ h2 h3 h4

/-- The fuel of the evaluator does not matter: two runs of the selector that come back give the same list. `Flow` speaks of some fuel and `SlotSpread` of a given one. -/
theorem selector_same (T : BlenderProof.Texts) {n m : Nat} (cs : List (FeedItem X)) {o o' : Selected X} (e : runSelector T R n q cs = .ok o) (e' : runSelector T R m q cs = .ok o') : o = o' := LoadProof.selector_same T R q cs e e'
end

/-! ## 2. The count of a request -/

/-- **Any finished run of For You has the count**, for any load that `SlotSpread` covers, if Phoenix gave at most 35 posts. `Account` says:

* Phoenix's posts are the shown ones, and those that went in three steps: to the filter for a pushed post, `n + k - 35` in the selector, and to the cut. `n` posts came to the selector, and `k` ads are chosen.
* Each ad of the sources came to the selector, or an early filter took it. The selector chooses among those that came, at most nine.
* Each chosen ad is shown, or the third filter takes it, or the cut does.
* The cut takes at most as many posts and ads as there are modules above 13. -/
theorem account {X : Type} {D : OuterSource.Reads X} {W : World D} {s : Live X} {h : History X Built} {t : Trace (Query X) (FeedItem X) Built} {r : Delivery.Result (Query X) (FeedItem X)}
    {rs : List (Option (List (FeedItem X)))} {out : Selected X} {place key : X → Int} {l : SlotProof.Load} {p : Nat} {plan : Nat → List (Nat × Entry.Frame)} (F : Flow W s h t r rs out)
    (Q : SlotProof.Request W.blender r.query (early W.filters r.query (merged rs)).1 place key l p plan) (few : (postsOf (phoenixItems s h r.query rs)).length ≤ 35) :
    Account W.blender W.filters r.query (phoenixItems s h r.query rs) (merged rs) out.items r.selected := LoadProof.account F Q few

/-- **From the call to the response**, for all four For You methods at the declared defaults. If a method comes back, it refused the request, or the viewer is a test user and the feed is empty, or the feed `f` in the response
has the count. Then the posts at the selector are Phoenix's, 35 at most. Nothing is assumed of the load, of the number of posts, or of what a filter, the selector or the cut did. -/
theorem request_count {A : Type} {D : OuterSource.Reads (Held A)} (U : Rest A) (K : History (Held A) Built → Knobs A) {W : History (Held A) Built → World D} (s : Live (Held A)) (d : (liveLinked U s).Sound) (T : FromTexts D W s)
    (J : Pair.InPhoenix (fun h => pairOf U (K h)) (liveLinked U s)) (z : Quiet s) (e : Method)
    (carousel : ∀ h v, (W h).blender.kind ((liveLinked U s).carousel v) = "Item::VideoCarousel")
    (C : ∀ h q u r rs out, (liveLinked U s).ForYouDid h q u r → Flow (W h) (liveLinked U s) h u r rs out → Settled (W h).blender r.query (early (W h).filters r.query (merged rs)).1)
    (n : Nat) (meta_ : Held A) (p : Option Entry.ProtoQuery) (os : List (String × String)) {h t : History (Held A) Built} {v : V (Held A)} {outs : List (V (Held A))}
    (done : ends U e h (ServerProof.run ((liveLinked U s).server.world (n + 6)) e.text [(liveLinked U s).server.server, requestV meta_ p (e.given os)] h) = .ok (v, outs) t) :
    (∃ err, v = .err (statusV err) ∧ ServerProof.Refused p err t) ∨
    ∃ q f h', Response U s e meta_ q f (h ++ t) v ∧ ((q.userId ∈ Entry.testUsers ∧ f = ⟨[], none⟩) ∨
      ∃ u r rs out, let phoenix := phoenixItems (liveLinked U s) h' r.query rs
        (liveLinked U s).ForYouDid h' q u r ∧ Flow (W h') (liveLinked U s) h' u r rs out ∧ (postsOf phoenix).length ≤ 35 ∧
        Account (W h').blender (W h').filters r.query phoenix (merged rs) out.items f.items) := LoadProof.request_count U K s d T J z e carousel C n meta_ p os done

/-- **A post that a filter takes before the selector is a copy of the pushed post.** The other of the two early filters takes only ads. -/
theorem lost_before {X : Type} (F : OuterFilter.Reads X) (q : Query X) (cs : List (FeedItem X)) {i : FeedItem X} (m : i ∈ (early F q cs).2) {p : Entry.Post} (post : i.item = .post p) :
    ∃ id, q.pushToHomePostId = some id ∧ (p.tweetId = id ∨ p.retweetedTweetId = id) := early_takes F q cs m post

/-- **If Phoenix gave no post that was served before, the third filter changes nothing, on or off.** `served_ids` are those of the same query. That Phoenix gives none is not proved here. In the release it has
`PreviouslyServedPostsFilter` for it, which `EnableServedFilterAllRequests` turns on by default for each request. -/
theorem late_idle {X : Type} {D : OuterSource.Reads X} {W : World D} {s : Live X} {h : History X Built} {t : Trace (Query X) (FeedItem X) Built} {r : Delivery.Result (Query X) (FeedItem X)}
    {rs : List (Option (List (FeedItem X)))} {out : Selected X} (F : Flow W s h t r rs out) (fresh : ∀ p ∈ postsOf (phoenixItems s h r.query rs), p.tweetId ∉ r.query.servedIds) :
    late W.filters r.query out.items = (out.items, []) := LoadProof.late_idle F fresh

/-! ## 3. What follows for a page -/

section
variable {X : Type} {R : Reads X} {F : OuterFilter.Reads X} {q : Query X} {phoenix cs out shown : List (FeedItem X)} (A : Account R F q phoenix cs out shown)
include A

/-- **When all of Phoenix's posts are shown**: no pushed post, at most 13 modules, and posts and chosen ads fit into 35 places. -/
theorem all_shown (push : q.pushToHomePostId = none) (few : (modulesIn R out).length ≤ 13) (room : (postsOf phoenix).length + (adsOf R out).length ≤ 35) : (postsOf shown).length = (postsOf phoenix).length := A.all_shown push few room

/-- **Then a lost post always stands against an ad that is shown**, if the third filter is off, there is no pushed post and at most 13 modules. `m` shown ads cost exactly `n + m - 35` posts. `unseen_ad` breaks
it with the filter on and `cut_too` with 14 modules. A pushed post costs its ordinary copy without any ad (`lost_before`). -/
theorem quiet_page (page : (postsOf phoenix).length ≤ 35) (push : q.pushToHomePostId = none) (few : (modulesIn R out).length ≤ 13) (off : OuterFilter.adjacentOn F q = false) :
    (postsOf phoenix).length - (postsOf shown).length = (postsOf phoenix).length + (adsOf R shown).length - 35 ∧ (postsOf phoenix).length ≤ (postsOf shown).length + (adsOf R shown).length := A.quiet_page page push few off

/-- **The same if the third filter took nothing**, on or off. `late_idle` gives that. -/
theorem idle_page (page : (postsOf phoenix).length ≤ 35) (push : q.pushToHomePostId = none) (few : (modulesIn R out).length ≤ 13) (idle : (late F q out).2 = []) :
    (postsOf phoenix).length - (postsOf shown).length = (postsOf phoenix).length + (adsOf R shown).length - 35 ∧ (postsOf phoenix).length ≤ (postsOf shown).length + (adsOf R shown).length := A.idle_page page push few idle

/-- **How many ads there are at most.** The response has no more than the selector chose, that no more than came to it, and that no more than the sources gave. -/
theorem ads_only_go : (adsOf R shown).length ≤ (adsOf R out).length ∧ (adsOf R out).length ≤ (adsOf R (early F q cs).1).length ∧ (adsOf R (early F q cs).1).length ≤ (adsOf R cs).length := by
  have a := A.sent; have b := A.offered; have c := A.ads; omega

/-- **The least that is shown.** At most nine posts go for ads, whatever the ad server sends. More go only as copies of a pushed post, or for modules above 13. -/
theorem at_least (page : (postsOf phoenix).length ≤ 35) : (postsOf phoenix).length ≤ (postsOf shown).length + (postsOf (early F q cs).2).length + 9 + ((modulesIn R out).length - 13) := A.at_least page

/-- **The cut takes no post and no ad if there are at most 13 modules.** -/
theorem no_cut (few : (modulesIn R out).length ≤ 13) : postsOf ((late F q out).1.drop 48) = [] ∧ adsOf R ((late F q out).1.drop 48) = [] := A.no_cut few
end

/-- **The third filter is off at its declared default.** It is the one step in which an ad can cost a post and then go. -/
theorem third_off {A : Type} {D : OuterSource.Reads (Held A)} {W : World D} {q : Query (Held A)} {fs : List (String × Val (Held A))} (direct : W.blender.field (.query q) "params" = .struct "Params" fs)
    (unset : AtDefault W.blender fs "EnableAdAdjacentServedFilter") : OuterFilter.adjacentOn W.filters q = false := LoadProof.third_off direct unset

/-! ## 4. It is about something -/

open OuterComposition.Example (Z U noReplies asked)
open LoadProof.Example (Setup server world answer busy steps twelve later tally)

/-- **A server for which nothing is left to assume.** For each published `Setup`, every finished request to it is refused, is for a test user, or has the count. Its clients and Phoenix are made up. -/
theorem counted {S : Setup} (P : S.Plain) (few : S.c.ads.length + S.c.prompts < 2 ^ 50) (e : Method) (n : Nat) (meta_ : Z) (p : Option Entry.ProtoQuery) (os : List (String × String)) {h t : History Z Built} {v : V Z} {outs : List (V Z)}
    (done : ends U e h (ServerProof.run ((liveLinked U (server S)).server.world (n + 6)) e.text [(liveLinked U (server S)).server.server, requestV meta_ p (e.given os)] h) = .ok (v, outs) t) :
    (∃ err, v = .err (statusV err) ∧ ServerProof.Refused p err t) ∨
    ∃ q f h', Response U (server S) e meta_ q f (h ++ t) v ∧ ((q.userId ∈ Entry.testUsers ∧ f = ⟨[], none⟩) ∨
      ∃ u r rs out, let phoenix := phoenixItems (liveLinked U (server S)) h' r.query rs
        (liveLinked U (server S)).ForYouDid h' q u r ∧ Flow (world S) (liveLinked U (server S)) h' u r rs out ∧ (postsOf phoenix).length ≤ 35 ∧
        Account (world S).blender (world S).filters r.query phoenix (merged rs) out.items f.items) := LoadProof.Example.counted P few e n meta_ p os done

/-- **One whole call of `get_for_you_feed` that finished**, with 35 posts of Phoenix, twelve ads and 14 prompts. The response has 25 posts, 9 ads and the prompts, and `Account` is true of it. -/
theorem finished : ∃ v outs t, answer (busy 35 14) = .ok (v, outs) t ∧ ∃ q f h' u r rs out, let s := liveLinked U (server (busy 35 14)); let W := world (busy 35 14)
    v = .ok (ServerProof.respondV (Method.plain.header s.server OuterComposition.Example.caller) (ServerProof.feedMessage f)) ∧ tally (f.items.map OuterComposition.Example.shown) = (25, 9, 14) ∧
    s.ForYouDid h' q u r ∧ Flow W s h' u r rs out ∧ Account W.blender W.filters r.query (phoenixItems s h' r.query rs) (merged rs) out.items f.items := LoadProof.Example.finished

/-! ## 5. Examples and counterexamples

Each pair is posts and ads: at the selector, in its choice, after the third filter, in the response. The single number is the modules of the choice. Posts, ads, prompts and Phoenix are made up. -/

/-- **Nine ads cost nothing on a page of 26 posts, and nine posts on a page of 35.** -/
theorem room : steps { c := { posts := 26, ads := twelve } } (asked none) = some ⟨(26, 12), 1, (26, 9), (26, 9), (26, 9)⟩ ∧
    steps { c := { posts := 35, ads := twelve } } (asked none) = some ⟨(35, 12), 1, (26, 9), (26, 9), (26, 9)⟩ := Example.room

/-- **"No more posts are lost than ads are shown" is false with 14 prompts.** 35 posts and 12 ads come to the selector. The response has 25 posts, 9 ads and the prompts. So ten posts are lost against nine ads: nine in the
selector and one at the cut. **With 13 prompts the cut takes nothing**, and 26 posts are left. -/
theorem cut_too : steps { c := { posts := 35, ads := twelve, prompts := 14 } } (asked none) = some ⟨(35, 12), 14, (26, 9), (26, 9), (25, 9)⟩ ∧
    steps { c := { posts := 35, ads := twelve, prompts := 13 } } (asked none) = some ⟨(35, 12), 13, (26, 9), (26, 9), (26, 9)⟩ := Example.cut_too

/-- **It is false with the third filter on, too**, if all posts were served before. A post goes for an ad, then the ad goes, and the post does not come back. With the filter off, as published, the ad stays. It also stays with
the filter on if no post was served before. **The first page takes two settings that are not the published ones**: this filter on, and `EnableServedFilterAllRequests` off, as Phoenix else takes such posts out itself. -/
theorem unseen_ad : let served := (List.range 35).map (· + 1)
    steps { c := { posts := 35, ads := [(100, 900, 1)], adjacent := true } } (asked none served) = some ⟨(35, 1), 1, (34, 1), (34, 0), (34, 0)⟩ ∧
    steps { c := { posts := 35, ads := [(100, 900, 1)] } } (asked none served) = some ⟨(35, 1), 1, (34, 1), (34, 1), (34, 1)⟩ ∧
    steps { c := { posts := 35, ads := [(100, 900, 1)], adjacent := true } } (asked none [99]) = some ⟨(35, 1), 1, (34, 1), (34, 1), (34, 1)⟩ := Example.unseen_ad

/-- **The default matters.** If somebody sets `AdsLaterKeepPct` to 50, a viewer without Premium gets 30 posts and 5 ads on this later page. A Premium viewer gets 26 posts and 9 ads, as before.
Which slots go is decided by `unit_hash`. The one here is made up and drops every second slot, so 30 and 5 are not X's numbers. -/
theorem thinner : let half := [("AdsLaterKeepPct", BlenderProof.nat 50)]; let c := { posts := 35, ads := twelve }
    (steps { c, sets := half } later).map (·.shown) = some (30, 5) ∧ (steps { c, sets := half, level := some "SubscriptionLevel::Premium" } later).map (·.shown) = some (26, 9) := Example.thinner

end AdLoadPath
