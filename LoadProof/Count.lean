import LoadProof.Defaults
import LoadProof.Fuel
import SlotSpread
import OuterComposition

/-!
**Where the posts and the ads of one request go**, from the answers of the sources to the response.

`SlotSpread` counts for the selector alone, for a page that is given. Here the page is what the first two filters of the same request left (`Flow.blended`), and the list goes on to the third filter and to the
cut at 48. `Account` has the whole count. It needs a `SlotProof.Request` for that page, which `LoadProof.Defaults` gives for the published switches.
-/
namespace LoadProof
open ServerProof (FeedItem Item Query History)
open WiringProof PathProof
open BlenderProof (published Selected Reads runSelector postsOf)
open SlotProof (adsOf)
open OuterFilter (early late)
open OuterComposition
open ForYou
open OutputProof.Linked (Held Rest)
open SharedTimeline (liveLinked madeOf)

variable {X : Type}

/-! ## Counting -/

/-- The items that are neither a post nor an ad: prompts, frames, suggestions of accounts, a pushed post, the survey and the carousel. -/
def isModule (R : Reads X) (i : FeedItem X) : Bool := match i.item with | .post _ => false | .other x => R.kind x ≠ "Item::Ad" | _ => true
def modulesIn (R : Reads X) (is : List (FeedItem X)) : List (FeedItem X) := is.filter (isModule R)

theorem parts (R : Reads X) (is : List (FeedItem X)) : is.length = (postsOf is).length + (adsOf R is).length + (modulesIn R is).length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have one : (postsOf [i]).length + (adsOf R [i]).length + (modulesIn R [i]).length = 1 := by
      obtain ⟨n, item⟩ := i
      cases item with
      | other x => by_cases h : R.kind x = "Item::Ad" <;> simp [postsOf, adsOf, modulesIn, isModule, h]
      | _ => rfl
    have a : postsOf (i :: is) = postsOf [i] ++ postsOf is := by rw [posts_are]; exact List.filterMap_append (l := [i])
    have b : adsOf R (i :: is) = adsOf R [i] ++ adsOf R is := List.filterMap_append (l := [i])
    have c : modulesIn R (i :: is) = modulesIn R [i] ++ modulesIn R is := List.filter_append [i] is
    rw [a, b, c]; simp only [List.length_append, List.length_cons]; omega

theorem ads_append (R : Reads X) (a b : List (FeedItem X)) : adsOf R (a ++ b) = adsOf R a ++ adsOf R b := List.filterMap_append ..
theorem posts_append (a b : List (FeedItem X)) : postsOf (a ++ b) = postsOf a ++ postsOf b := by rw [posts_are, List.filterMap_append]
theorem ads_perm (R : Reads X) {a b : List (FeedItem X)} (h : (a.map (·.item)).Perm (b.map (·.item))) : (adsOf R a).Perm (adsOf R b) := by
  let f : Item X → Option X := fun | .other x => if R.kind x = "Item::Ad" then some x else none | _ => none
  have by_item (l : List (FeedItem X)) : (l.map (·.item)).filterMap f = adsOf R l := by rw [List.filterMap_map]; rfl
  have p := h.filterMap f
  rwa [by_item, by_item] at p

/-! ## The filters -/

section
variable (F : OuterFilter.Reads X) (q : Query X) (cs : List (FeedItem X))

theorem when_perm {b : Bool} {r : List (FeedItem X) × List (FeedItem X)} (h : (r.1 ++ r.2).Perm cs) : ((OuterFilter.when b r cs).1 ++ (OuterFilter.when b r cs).2).Perm cs := by
  unfold OuterFilter.when; split
  · exact h
  · simp

/-- The first two filters give each item back once, as kept or as taken. -/
theorem early_perm : ((early F q cs).1 ++ (early F q cs).2).Perm cs := by
  unfold early
  dsimp only
  have a := when_perm cs (b := OuterFilter.organicOn F q) (OuterFilter.organic_keeps F cs).2
  have b := when_perm (OuterFilter.when (OuterFilter.organicOn F q) (OuterFilter.organic F cs) cs).1 (b := OuterFilter.pushOn q) (OuterFilter.push_keeps q _).2
  refine List.Perm.trans ?_ a
  refine List.Perm.trans ?_ (b.append_right _)
  rw [List.append_assoc]
  exact (List.perm_append_comm).append_left _

/-- **A post that they take is a copy of the pushed post.** `OrganicSameAuthorAdFilter` takes only ads. -/
theorem early_takes {i : FeedItem X} (m : i ∈ (early F q cs).2) {p : Entry.Post} (post : i.item = .post p) : ∃ id, q.pushToHomePostId = some id ∧ (p.tweetId = id ∨ p.retweetedTweetId = id) := by
  unfold early at m
  dsimp only at m
  rcases List.mem_append.1 m with m | m
  · unfold OuterFilter.when at m
    split at m
    · obtain ⟨-, x, a, ad, -⟩ := (OuterFilter.organic_gone F cs i).1 m
      unfold OuterFilter.adOf at ad; rw [post] at ad; cases ad
    · cases m
  · unfold OuterFilter.when at m
    split at m
    · next on =>
      obtain ⟨id, h⟩ := Option.isSome_iff_exists.1 (show q.pushToHomePostId.isSome = true from on)
      obtain ⟨-, p', e, w⟩ := (OuterFilter.push_gone q h _ i).1 m
      rw [post] at e; injection e with e
      exact ⟨id, h, e ▸ w⟩
    · cases m

theorem early_none (h : q.pushToHomePostId = none) : postsOf (early F q cs).2 = [] := no_posts fun i m p e => by
  obtain ⟨_, h', _⟩ := early_takes F q cs m e; rw [h] at h'; cases h'

/-- The third filter gives each item back once too, but it may move an ad. -/
theorem late_perm : ((late F q cs).1.map (·.item) ++ (late F q cs).2.map (·.item)).Perm (cs.map (·.item)) := by
  unfold late OuterFilter.when; split
  · exact OuterFilter.adjacent_perm F q cs
  · simp

theorem late_posts : (postsOf (late F q cs).1).Perm (postsOf cs) := by
  unfold late OuterFilter.when; split
  · exact OuterFilter.adjacent_posts F q cs
  · exact List.Perm.refl _

theorem late_off (h : OuterFilter.adjacentOn F q = false) : late F q cs = (cs, []) := by unfold late OuterFilter.when; rw [h]; rfl
end

/-! ## The count -/

/-- **The count of one request.** `phoenix` are the items of `ScoredPostsSource`, `cs` those of all sources, `out` the choice of the selector and `shown` the items of the response.

Ads are counted at four places, and the numbers can all differ: what the sources gave (`cs`), what came to the selector (`early … .1`), what it chose (`out`), and what the response has (`shown`). -/
structure Account (R : Reads X) (F : OuterFilter.Reads X) (q : Query X) (phoenix cs out shown : List (FeedItem X)) : Prop where
  /-- **Phoenix's posts are the posts of the response, and those lost in three steps**: to the filter for the pushed post, to the places of ads in the selector, and to the cut. There is no fourth. The number for
  the selector is `n + k - 35`, or 0 if that is negative, where `n` posts came to it and `k` ads are in its choice. -/
  posts : (postsOf phoenix).length = (postsOf shown).length + (postsOf (early F q cs).2).length + ((postsOf (early F q cs).1).length + (adsOf R out).length - 35) + (postsOf ((late F q out).1.drop 48)).length
  page : (postsOf (early F q cs).1).length + (postsOf (early F q cs).2).length = (postsOf phoenix).length
  /-- Each ad of the sources came to the selector, or one of the first two filters took it. -/
  sent : (adsOf R cs).length = (adsOf R (early F q cs).1).length + (adsOf R (early F q cs).2).length
  /-- The selector chooses among the ads that came to it. It can leave some out. -/
  offered : (adsOf R out).length ≤ (adsOf R (early F q cs).1).length
  /-- **Each ad of the choice is shown, or the third filter takes it, or the cut does.** -/
  ads : (adsOf R out).length = (adsOf R shown).length + (adsOf R (late F q out).2).length + (adsOf R ((late F q out).1.drop 48)).length
  nine : (adsOf R out).length ≤ 9
  /-- Posts and ads fill at most 35 places of the choice, so the cut takes nothing unless there are more than 13 modules. -/
  cut : (postsOf ((late F q out).1.drop 48)).length + (adsOf R ((late F q out).1.drop 48)).length ≤ (modulesIn R out).length - 13

section
variable {D : OuterSource.Reads X} {W : World D} {s : Live X} {h : History X Built} {t : StageProof.Trace (Query X) (FeedItem X) Built} {r : Delivery.Result (Query X) (FeedItem X)}
  {rs : List (Option (List (FeedItem X)))} {out : Selected X} {place key : X → Int} {l : SlotProof.Load} {p : Nat} {plan : Nat → List (Nat × Entry.Frame)}

/-- **Every finished request has it**, if Phoenix gave at most 35 posts. `Q` is what `SlotSpread` asks for, about the page that the first two filters of this very request left, and about any load that it covers. -/
theorem account (F : Flow W s h t r rs out) (Q : SlotProof.Request W.blender r.query (early W.filters r.query (merged rs)).1 place key l p plan) (few : (postsOf (phoenixItems s h r.query rs)).length ≤ 35) :
    Account W.blender W.filters r.query (phoenixItems s h r.query rs) (merged rs) out.items r.selected := by
  obtain ⟨n, ran⟩ := F.blended
  obtain ⟨o, ran', B⟩ := SlotSpread.comes_back Q 0
  obtain rfl := selector_same _ _ _ _ ran ran'
  have page : (postsOf (early W.filters r.query (merged rs)).1).length + (postsOf (early W.filters r.query (merged rs)).2).length = (postsOf (phoenixItems s h r.query rs)).length := by
    rw [← F.all_phoenix, ← List.length_append, ← posts_append]
    exact ((early_perm W.filters r.query (merged rs)).filterMap _).length_eq
  have step := SlotSpread.posts_shown Q ran'
  have third := (late_posts W.filters r.query out.items).length_eq
  have thirdAds := (ads_perm W.blender (a := (late W.filters r.query out.items).1 ++ (late W.filters r.query out.items).2) (b := out.items) (by rw [List.map_append]; exact late_perm W.filters r.query out.items)).length_eq
  rw [ads_append, List.length_append] at thirdAds
  have cutPosts : (postsOf r.selected).length + (postsOf ((late W.filters r.query out.items).1.drop 48)).length = (postsOf (late W.filters r.query out.items).1).length := by
    rw [F.selected, ← List.length_append, ← posts_append, List.take_append_drop]
  have cutAds : (adsOf W.blender r.selected).length + (adsOf W.blender ((late W.filters r.query out.items).1.drop 48)).length = (adsOf W.blender (late W.filters r.query out.items).1).length := by
    rw [F.selected, ← List.length_append, ← ads_append, List.take_append_drop]
  have nine := B.nine
  have all : (late W.filters r.query out.items).1.length + (late W.filters r.query out.items).2.length = out.items.length := by simpa using (late_perm W.filters r.query out.items).length_eq
  have p1 := parts W.blender out.items
  have p2 := parts W.blender ((late W.filters r.query out.items).1.drop 48)
  rw [List.length_drop] at p2
  have small : (postsOf out.items).length + (adsOf W.blender out.items).length ≤ 35 := by
    split at step
    · next e => rw [step, e]; simp only [List.length_nil]; omega
    · omega
  have sent := (ads_perm W.blender ((early_perm W.filters r.query (merged rs)).map (·.item))).length_eq
  rw [ads_append, List.length_append] at sent
  refine ⟨?_, page, sent.symm, B.ads.length_le, by omega, nine, by omega⟩
  split at step
  · next e => rw [e]; simp only [List.length_nil]; omega
  · omega
end

namespace Account
variable {R : Reads X} {F : OuterFilter.Reads X} {q : Query X} {phoenix cs out shown : List (FeedItem X)} (A : Account R F q phoenix cs out shown)
include A

/-- With at most 13 modules in the choice the cut takes no post and no ad. -/
theorem no_cut (few : (modulesIn R out).length ≤ 13) : postsOf ((late F q out).1.drop 48) = [] ∧ adsOf R ((late F q out).1.drop 48) = [] := by
  have := A.cut
  exact ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩

/-- **The least that is shown**: at most nine posts go for ads, besides the copies of a pushed post and what modules push out. -/
theorem at_least (page : (postsOf phoenix).length ≤ 35) : (postsOf phoenix).length ≤ (postsOf shown).length + (postsOf (early F q cs).2).length + 9 + ((modulesIn R out).length - 13) := by
  have a := A.posts; have b := A.page; have c := A.nine; have d := A.cut; omega

/-- **When every post of Phoenix is shown**: no pushed post, room for the ads, and few modules. -/
theorem all_shown (push : q.pushToHomePostId = none) (few : (modulesIn R out).length ≤ 13) (room : (postsOf phoenix).length + (adsOf R out).length ≤ 35) : (postsOf shown).length = (postsOf phoenix).length := by
  have a := A.posts; have b := A.page
  rw [early_none F q cs push] at a b; rw [(A.no_cut few).1] at a
  simp only [List.length_nil] at a b; omega

/-- **The number of posts and of ads in the response**, without a pushed post, with few modules, and if the third filter takes nothing. Then each lost post stands against an ad of the response. -/
theorem idle_page (page : (postsOf phoenix).length ≤ 35) (push : q.pushToHomePostId = none) (few : (modulesIn R out).length ≤ 13) (idle : (late F q out).2 = []) :
    (postsOf phoenix).length - (postsOf shown).length = (postsOf phoenix).length + (adsOf R shown).length - 35 ∧ (postsOf phoenix).length ≤ (postsOf shown).length + (adsOf R shown).length := by
  have a := A.posts; have b := A.page; have c := A.ads; have d := A.no_cut few; have e := A.nine
  rw [early_none F q cs push] at a b; rw [d.1] at a; rw [d.2, idle] at c
  simp only [List.length_nil, show adsOf R ([] : List (FeedItem X)) = [] from rfl] at a b c; omega

/-- The same with the third filter off. -/
theorem quiet_page (page : (postsOf phoenix).length ≤ 35) (push : q.pushToHomePostId = none) (few : (modulesIn R out).length ≤ 13) (off : OuterFilter.adjacentOn F q = false) :
    (postsOf phoenix).length - (postsOf shown).length = (postsOf phoenix).length + (adsOf R shown).length - 35 ∧ (postsOf phoenix).length ≤ (postsOf shown).length + (adsOf R shown).length :=
  A.idle_page page push few (by rw [late_off F q out off])
end Account

/-! ## The third filter and what was served before -/

/-- **If Phoenix gave no post that was served before, the third filter changes nothing, on or off.** It only acts on an ad next to such a post, and the selector has no post that Phoenix did not give. -/
theorem late_idle {D : OuterSource.Reads X} {W : World D} {s : Live X} {h : History X Built} {t : StageProof.Trace (Query X) (FeedItem X) Built} {r : Delivery.Result (Query X) (FeedItem X)}
    {rs : List (Option (List (FeedItem X)))} {out : Selected X} (F : Flow W s h t r rs out) (fresh : ∀ p ∈ postsOf (phoenixItems s h r.query rs), p.tweetId ∉ r.query.servedIds) :
    late W.filters r.query out.items = (out.items, []) := by
  obtain ⟨n, ran⟩ := F.blended
  have calm : ∀ i ∈ out.items, OuterFilter.isServed r.query.servedIds i = false := fun i m => by
    unfold OuterFilter.isServed
    cases e : OuterFilter.postOf i with
    | none => rfl
    | some p =>
      have post : i.item = .post p := by unfold OuterFilter.postOf at e; split at e <;> simp_all
      obtain ⟨j, mj, hj⟩ := BlenderProof.runSelector_mem ran m post
      have came : p ∈ postsOf (merged rs) := by
        rw [posts_are]; exact List.mem_filterMap.2 ⟨j, (OuterFilter.early_sublist W.filters r.query (merged rs)).subset mj, by unfold OuterFilter.postOf; rw [hj]⟩
      rw [F.all_phoenix] at came
      simpa using fresh p came
  unfold late OuterFilter.when
  split
  · exact OuterFilter.adjacent_idle W.filters r.query out.items calm
  · rfl

end LoadProof
