import OuterCompositionProof.Conditions

/-!
One finished run of For You, from the calls of its sources to its response, with every step between them given by a text.

`Flow` has the answers of the sources that were on, the first two filters, the selector, the third filter and the cut to 48. Each step takes what the one before it gave. The rest of the file says what
that means for a post: how often it can be there, and when it cannot be there.
-/
namespace OuterComposition
open ServerProof (FeedItem Item Query History)
open WiringProof PathProof
open StageProof (Trace sourceCall)
open BlenderProof (published Left Selected runSelector postsOf)
open OuterFilter (early late)
open ForYou

variable {X : Type} {D : OuterSource.Reads X}

/-- **What the join of For You got from the source `k`**, for the query `q`.

* `ScoredPostsSource` gave the posts that Phoenix selected for `q`, in its order, and then its carousel (`Live.Fetched`).
* Each of the other seven gave the items that its text makes of the answers `C` of its clients. None is a post.
* Or its text ended in an `Err`. Then the runner takes no item from it. -/
inductive Answered (D : OuterSource.Reads X) (s : Live X) (h : History X Built) (q : Query X) : Built → Option (List (FeedItem X)) → Prop
  | phoenix {items : List (FeedItem X)} : s.Fetched h q items → Answered D s h q scoredPosts (some items)
  | gave {k : Built} {d : OuterSource.Kind} {C : OuterSource.Clients} {l : List OuterSource.Made} : OuterSource.kindOf k.type = some d → d.reply C (D.asked q) = .gave (.ok l) → Answered D s h q k (some (l.map D.feed))
  | failed {k : Built} {d : OuterSource.Kind} {C : OuterSource.Clients} {v : OuterSource.Val} : OuterSource.kindOf k.type = some d → d.reply C (D.asked q) = .gave (.error v) → Answered D s h q k none

/-- The sources of the constructor that were on. -/
def asked (s : Live X) (h : History X Built) (q : Query X) : List Built := forYou.sources.filter ((s.outer h).on · q)

/-- All items of the sources, in the order of the constructor. -/
def merged (rs : List (Option (List (FeedItem X)))) : List (FeedItem X) := rs.flatMap (·.getD [])

/-- **For You answered `r`, with the calls `t`. This is what it did with items.** `rs` are the answers of its sources, and `out` is what the text of `BlenderSelector` made of them. -/
structure Flow (W : World D) (s : Live X) (h : History X Built) (t : Trace (Query X) (FeedItem X) Built) (r : Delivery.Result (Query X) (FeedItem X))
    (rs : List (Option (List (FeedItem X)))) (out : Selected X) : Prop where
  /-- One join asked all of them, for the query that the response has. -/
  joined : Within [] t ((s.outerRun h).fetches.join ((asked s h r.query).map (sourceCall r.query))) rs
  each : rs.length = (asked s h r.query).length ∧ ∀ (i : Nat) k o, (asked s h r.query)[i]? = some k → rs[i]? = some o → Answered D s h r.query k o
  /-- The selector got what the two filters before it kept. -/
  blended : ∃ n, runSelector published W.blender n r.query (early W.filters r.query (merged rs)).1 = .ok out
  /-- The response has the first 48 items of what the third filter made of the choice. -/
  selected : r.selected = (late W.filters r.query out.items).1.take 48
  filtered : r.filtered = (early W.filters r.query (merged rs)).2 ++ (late W.filters r.query out.items).2
  /-- What the selector left out, and what was cut, goes to the side effects only. -/
  rest : ⟨.unit, "tokio::spawn", [StageRunner.taskOf forYou.effects { r with nonSelected := out.left.map Left.item ++ (late W.filters r.query out.items).1.drop 48 }]⟩ ∈ t

section
variable {W : History X Built → World D} {s : Live X} {h : History X Built} {q : Query X} {t : Trace (Query X) (FeedItem X) Built} {r : Delivery.Result (Query X) (FeedItem X)}

/-- **Every finished run of For You is such a flow.** Assumed is that the sources, the filters and the selector are their texts (`FromTexts`), and `Live.Sound`. -/
theorem flows (d : s.Sound) (T : FromTexts D W s) (did : s.ForYouDid h q t r) : ∃ rs out, Flow (W h) s h t r rs out := by
  obtain ⟨rs, c, join, sel, chosen, filtered, rest⟩ := OuterFilter.for_you_filters (T.filters h) did
  rw [ite_eq_left (selector_on (s.outer h) r.query)] at sel
  obtain ⟨_, _, _, _, ran⟩ := sel
  obtain ⟨n, out, e, rfl⟩ := T.selector h _ _ _ _ _ ran
  refine ⟨rs, out, join, ?_, ⟨n, e⟩, chosen, filtered, rest⟩
  obtain ⟨_, _, _, _, ran⟩ := id join
  refine ⟨OuterSource.answers_of T.sources h _ _ _ _ _ ran, fun i k o hk ho => ?_⟩
  by_cases first : k = scoredPosts
  · subst first
    obtain ⟨u, g⟩ := (d.join h _ _ _ _ ran).2 i _ o (by rw [List.getElem?_map]; exact congrArg (Option.map (sourceCall r.query)) hk) ho _ rfl
    obtain ⟨items, rfl, f⟩ := Live.fetched_of d g
    exact .phoenix f
  · obtain ⟨kd, hd⟩ := OuterSource.known (List.mem_filter.1 (List.mem_of_getElem? hk)).1 first
    obtain ⟨C, ⟨l, e, rfl⟩ | ⟨v, e, rfl⟩⟩ := T.sources.got ran hk ho hd
    · exact .gave hd e
    · exact .failed hd e
end

/-! ## Where the posts are from -/

theorem posts_are : (postsOf : List (FeedItem X) → List Entry.Post) = List.filterMap OuterFilter.postOf := rfl

theorem no_posts {is : List (FeedItem X)} (h : ∀ x ∈ is, ∀ p, x.item ≠ .post p) : postsOf is = [] := by
  rw [posts_are]
  refine List.filterMap_eq_nil_iff.2 fun x m => ?_
  unfold OuterFilter.postOf
  split
  · next p e => exact absurd e (h x m p)
  · rfl

/-- The posts of the first source, if it was on. -/
def phoenixItems (s : Live X) (h : History X Built) (q : Query X) (rs : List (Option (List (FeedItem X)))) : List (FeedItem X) :=
  if (s.outer h).on scoredPosts q then (rs.head?.getD none).getD [] else []

/-- A list only loses from one step to the next. -/
theorem sum_sublist {α : Type} (w : α → Nat) {as bs : List α} (sub : as.Sublist bs) : (as.map w).sum ≤ (bs.map w).sum := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega

theorem sum_perm {α : Type} (w : α → Nat) {as bs : List α} (p : as.Perm bs) : (as.map w).sum = (bs.map w).sum := (p.map w).sum_nat

namespace Flow
variable {W : World D} {s : Live X} {h : History X Built} {t : Trace (Query X) (FeedItem X) Built} {r : Delivery.Result (Query X) (FeedItem X)}
  {rs : List (Option (List (FeedItem X)))} {out : Selected X} (F : Flow W s h t r rs out)
include F

/-- The posts that came from the sources are those of `ScoredPostsSource`, which is the first one if it is on. -/
theorem all_phoenix : postsOf (merged rs) = postsOf (phoenixItems s h r.query rs) := by
  obtain ⟨len, each⟩ := F.each
  have src := SharedTimeline.for_you_bare.2.2.2.2
  have bare : ∀ (i : Nat) k o, (asked s h r.query)[i]? = some k → rs[i]? = some o → k ≠ scoredPosts → postsOf (o.getD []) = [] := by
    intro i k o hk ho ne
    cases each i k o hk ho with
    | phoenix => exact absurd rfl ne
    | gave => exact no_posts fun x m p => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 m; exact OuterSource.feed_no_post D y p
    | failed => rfl
  have flat : ∀ (l : List (Option (List (FeedItem X)))), (∀ o ∈ l, postsOf (o.getD []) = []) → postsOf (merged l) = [] := by
    intro l none_
    rw [posts_are, merged, List.filterMap_flatMap]
    exact List.flatMap_eq_nil_iff.2 none_
  unfold phoenixItems
  by_cases on : (s.outer h).on scoredPosts r.query = true
  · rw [ite_eq_left on]
    have ks : asked s h r.query = scoredPosts :: forYou.sources.tail.filter ((s.outer h).on · r.query) := by
      unfold asked; rw [src, List.filter_cons, on]; rfl
    cases rs with
    | nil => rw [ks] at len; cases len
    | cons o rest =>
      have none_ : postsOf (merged rest) = [] := flat rest fun o' m => by
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 m
        have li : i + 1 < (asked s h r.query).length := by rw [← len]; have := (List.getElem?_eq_some_iff.1 hi).1; simpa using this
        refine bare (i+1) _ o' (List.getElem?_eq_getElem li) hi fun e => ?_
        have a := List.getElem?_eq_getElem li
        rw [e, ks, List.getElem?_cons_succ] at a
        exact SharedTimeline.for_you_bare.2.2.2.1 (List.mem_filter.1 (List.mem_of_getElem? a)).1
      show postsOf (o.getD [] ++ merged rest) = _
      rw [posts_are, List.filterMap_append, ← posts_are, none_, List.append_nil]
      rfl
  · rw [ite_eq_right on]
    refine flat rs fun o m => ?_
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 m
    have li : i < (asked s h r.query).length := len ▸ (List.getElem?_eq_some_iff.1 hi).1
    refine bare i _ o (List.getElem?_eq_getElem li) hi fun e => on ?_
    exact (List.mem_filter.1 (e ▸ List.getElem_mem li : scoredPosts ∈ asked s h r.query)).2

/-- **For any weights, the posts of the response weigh no more than those of Phoenix.** Each step only drops or moves posts. With the weight 1 for one post this counts it, and with 1 for all it counts
the posts. -/
theorem weighs (w : Entry.Post → Nat) : ((postsOf r.selected).map w).sum ≤ ((postsOf (phoenixItems s h r.query rs)).map w).sum := by
  obtain ⟨n, ran⟩ := F.blended
  rw [← F.all_phoenix, F.selected]
  refine Nat.le_trans (sum_sublist w ((List.take_sublist 48 _).filterMap _)) ?_
  have third : ((postsOf (late W.filters r.query out.items).1).map w).sum = ((postsOf out.items).map w).sum := by
    unfold OuterFilter.late OuterFilter.when
    split
    · exact sum_perm w (OuterFilter.adjacent_posts _ _ _)
    · rfl
  refine Nat.le_trans (Nat.le_of_eq third) (Nat.le_trans (BlenderProof.runSelector_weighs ran) (sum_sublist w ((OuterFilter.early_sublist _ _ _).filterMap _)))

/-- **No post is in the response more often than Phoenix gave it**, and none is new or changed. -/
theorem count (p : Entry.Post) : (postsOf r.selected).count p ≤ (postsOf (phoenixItems s h r.query rs)).count p := by
  rw [← BlenderProof.count_one, ← BlenderProof.count_one]; exact F.weighs _

theorem fewer : (postsOf r.selected).length ≤ (postsOf (phoenixItems s h r.query rs)).length := by
  have one : ∀ l : List Entry.Post, (l.map fun _ => 1).sum = l.length := fun l => by
    induction l with
    | nil => rfl
    | cons _ l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; omega
  rw [← one, ← one]; exact F.weighs _

/-- At most 48 items. -/
theorem at_most : r.selected.length ≤ 48 := by rw [F.selected, List.length_take]; exact Nat.min_le_left ..

/-- **An ad goes for a post that Phoenix gave, whatever becomes of the post.** The filter is on, and `i` is an ad of an account that is behind such a post. The filter takes it out, and the selector does not
get it. Nothing is said about the post: the selector may leave it out, or the cut may. `Many.lean` has requests in which that happens. -/
theorem ad_for_post {i : FeedItem X} {x : X} {a : OuterFilter.Ad} (on : OuterFilter.organicOn W.filters r.query = true) (came : i ∈ merged rs) (ad : OuterFilter.adOf W.filters i = some (x, a))
    (known : OuterFilter.isU64 a.author = true) {p : Entry.Post} (post : p ∈ postsOf (phoenixItems s h r.query rs)) (behind : OuterFilter.Behind p a.author.toNat) :
    i ∈ r.filtered ∧ i ∉ (early W.filters r.query (merged rs)).1 := by
  rw [← F.all_phoenix, posts_are] at post
  obtain ⟨j, mj, hj⟩ := List.mem_filterMap.1 post
  have hj : j.item = .post p := by unfold OuterFilter.postOf at hj; split at hj <;> simp_all
  have gone := (OuterFilter.organic_gone W.filters (merged rs) i).2 ⟨came, x, a, ad, known, j, mj, p, hj, behind⟩
  have away : i ∉ (OuterFilter.organic W.filters (merged rs)).1 := fun kept => by
    unfold OuterFilter.organic at gone kept
    have a := (List.mem_filter.1 kept).2
    have b := (List.mem_filter.1 gone).2
    rw [a] at b
    cases b
  rw [F.filtered]
  unfold OuterFilter.early OuterFilter.when
  dsimp only
  rw [on, ite_eq_left rfl]
  refine ⟨List.mem_append_left _ (List.mem_append_left _ gone), fun m => away ?_⟩
  split at m
  · exact (OuterFilter.push_keeps _ _).1.subset m
  · exact m
end Flow

end OuterComposition
