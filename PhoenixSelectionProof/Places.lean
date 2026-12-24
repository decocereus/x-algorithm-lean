import EarlySelectionProof.Request
import LateSelectionProof.Response

/-!
What the two halves say together about the posts of the result.

`LateSelectionProof` needs different ids for some of its theorems and takes them as given. `EarlySelectionProof` proves them for the posts that reach the scorers. This file is about lists of posts.
`Request.lean` ties the lists to one run.
-/
namespace PhoenixSelectionProof
open Bridge (Val FloatModel)
open TopKProof (Request)
open FiveProof (Whole Outer whole chosen rivals copies rest)
open EarlySelectionProof (Settled)
open LateSelectionProof
variable {F : Type}

/-- `get_original_tweet_id`, of what both kinds of posts have. -/
def originalOf (b : Brief F) : Nat := b.repost.getD b.id
theorem whole_original (w : Whole F) : originalOf (Whole.brief w) = w.original := rfl
theorem late_original (p : Late F) : originalOf p.brief = p.original := rfl

section
variable {r : Request F} {fm : FloatModel F} {carousel : Whole F → F} {final order : List (Whole F)} (K : Whole F → Nat)

/-- The copies for the carousel are copies of different posts. -/
theorem copies_distinct (marked : ∀ w : Whole F, K w.mark = K w) (l : List (Whole F)) (d : (l.map K).Nodup) :
    ((copies whole r fm carousel l).map K).Nodup ∧ ∀ x ∈ (copies whole r fm carousel l).map K, x ∈ l.map K := by
  unfold copies
  split
  · have e : K ∘ (whole (F := F)).mark = K := funext marked
    rw [List.map_map, e]
    refine ⟨?_, fun x m => ?_⟩
    · refine List.Nodup.sublist ((List.take_sublist _ _).map _) ?_
      refine (List.Perm.nodup_iff ((List.mergeSort_perm _ _).map _)).mpr ?_
      exact List.Nodup.sublist (List.filter_sublist.map _) d
    · obtain ⟨w, mw, rfl⟩ := List.mem_map.mp m
      exact List.mem_map.mpr ⟨w, (List.mem_filter.mp (List.mem_mergeSort.mp (List.mem_of_mem_take mw))).1, rfl⟩
  · exact ⟨List.Pairwise.nil, fun x m => by simp at m⟩

/-- **If the scored posts are different, so are the selected ones**, with the copies for the carousel. A copy is of a post that has none of the 50 places. -/
theorem selected_distinct (cleared : ∀ w : Whole F, K w.clear = K w) (marked : ∀ w : Whole F, K w.mark = K w) (same : order.Perm (rivals whole r final))
    (d : (final.map K).Nodup) : ((chosen whole r fm carousel order final).1.map K).Nodup := by
  have clear : ((final.filter fun c => TopKProof.carouselOnly r (whole.post c)).map (whole (F := F)).clear).map K =
      (final.filter fun c => TopKProof.carouselOnly r (whole.post c)).map K := by
    rw [List.map_map]
    exact List.map_congr_left fun w _ => cleared w
  have left : (rest whole r order final).map K = (order.drop 50).map K ++ (final.filter fun c => TopKProof.carouselOnly r (whole.post c)).map K := by
    show (order.drop 50 ++ (final.filter fun c => TopKProof.carouselOnly r (whole.post c)).map (whole (F := F)).clear).map K = _
    rw [List.map_append, clear]
  have cut : (order.take 50).map K ++ (order.drop 50).map K = order.map K := by rw [← List.map_append, List.take_append_drop]
  have all : ((order.take 50).map K ++ (rest whole r order final).map K).Perm (final.map K) := by
    rw [left, ← List.append_assoc, cut, ← List.map_append]
    refine List.Perm.map K ((same.append_right _).trans ?_)
    exact List.perm_append_comm.trans (List.filter_append_perm (fun c => TopKProof.carouselOnly r (whole.post c)) final)
  have n : ((order.take 50).map K ++ (rest whole r order final).map K).Nodup := (List.Perm.nodup_iff all).mpr d
  obtain ⟨n1, n2, n3⟩ := List.pairwise_append.mp (List.nodup_iff_pairwise_ne.mp n)
  obtain ⟨c1, c2⟩ := copies_distinct (r := r) (fm := fm) (carousel := carousel) K marked (rest whole r order final) (List.nodup_iff_pairwise_ne.mpr n2)
  show ((order.take 50 ++ copies whole r fm carousel (rest whole r order final)).map K).Nodup
  rw [List.map_append]
  exact List.nodup_iff_pairwise_ne.mpr (List.pairwise_append.mpr ⟨n1, List.nodup_iff_pairwise_ne.mp c1, fun x mx y my => n3 x mx y (c2 y my)⟩)
end

section
variable {R : Rules F} {fm : FloatModel F} {carousel : Whole F → F} {final order : List (Whole F)} {hs : List (Late F)} (key : Brief F → Nat)
variable (h : hs.map Late.brief = (chosen whole R.request fm carousel order final).1.map Whole.brief)
include h

/-- **The posts of the result are different**, if the selected ones are. -/
theorem result_distinct (d : ((chosen whole R.request fm carousel order final).1.map fun w => key (Whole.brief w)).Nodup) :
    ((R.result fm hs).map fun p => key p.brief).Nodup := by
  have e : hs.map (fun p => key p.brief) = (chosen whole R.request fm carousel order final).1.map fun w => key (Whole.brief w) := by
    have x := congrArg (List.map key) h
    rw [List.map_map, List.map_map] at x
    exact x
  have n : (((R.after fm hs).1 ++ (R.after fm hs).2).map fun p => key p.brief).Nodup :=
    (List.Perm.nodup_iff ((after_perm R fm hs).map fun p => key p.brief)).mpr (by rw [e]; exact d)
  rw [List.map_append] at n
  have front := List.nodup_iff_pairwise_ne.mpr (List.pairwise_append.mp (List.nodup_iff_pairwise_ne.mp n)).1
  exact List.Nodup.sublist ((List.take_sublist 35 (R.after fm hs).1).map _) front

/-- **What has a place after the 50th is not in the result**, for an id as for an original. -/
theorem after_fifty (d : (order.map fun w => key (Whole.brief w)).Nodup) {i : Nat} (late : 50 ≤ i) {w : Whole F} (place : order[i]? = some w) :
    key (Whole.brief w) ∉ (R.result fm hs).map fun p => key p.brief := by
  intro m
  obtain ⟨p, mp, e⟩ := List.mem_map.mp m
  have e : key p.brief = key (Whole.brief w) := e
  obtain ⟨u, mu, eu⟩ := from_first_fifty h (List.mem_of_mem_take mp)
  have back : w ∈ order.drop 50 := by
    refine List.mem_iff_getElem?.mpr ⟨i - 50, ?_⟩
    rw [List.getElem?_drop, show 50 + (i - 50) = i by omega]
    exact place
  have cut : ((order.take 50).map (fun w => key (Whole.brief w)) ++ (order.drop 50).map fun w => key (Whole.brief w)).Nodup := by
    rw [← List.map_append, List.take_append_drop]
    exact d
  have apart := (List.pairwise_append.mp (List.nodup_iff_pairwise_ne.mp cut)).2.2
  exact apart _ (List.mem_map.mpr ⟨u, mu, rfl⟩) _ (List.mem_map.mpr ⟨w, back, rfl⟩) ((congrArg key eu).trans e)
end

/-- **What one request gives.** `ws₀` are the posts that the hydrators left, `ws` those that the 22 early filters kept, `final` the same after the scorers and `order` their order in `select`. `hs`
are the selected posts after the late hydrators, and `R.result` are the posts of the response. No field is an assumption: `answered` proves each of them. -/
structure Answered (fm : FloatModel F) (R : Rules F) (carousel : Whole F → F) (ws₀ ws final order : List (Whole F)) (hs : List (Late F)) : Prop where
  /-- `hs` are the selected posts at the same places, with the same ids, reposted ids, scores and copy flags. -/
  places : hs.map Late.brief = (chosen whole R.request fm carousel order final).1.map Whole.brief
  /-- **No refill.** The result has 35 posts, or all selected posts that the late filters did not remove. -/
  length : (R.result fm hs).length = min 35 (hs.length - (R.after fm hs).2.length)
  /-- Each selected post is kept once or removed once. -/
  nothing_lost : ((R.after fm hs).1 ++ (R.after fm hs).2).Perm hs
  /-- **Where a post of the result comes from.** The first three late filters let it through, it had one of the first 50 places, and it is one that the early filters kept of the hydrated
  posts. -/
  source : ∀ p ∈ R.result fm hs, R.own p = true ∧ ∃ u ∈ order.take 50, Whole.brief u = p.brief ∧ ∃ w ∈ ws, u.post.post = w.post.post ∧ ∃ w₀ ∈ ws₀, w.post = w₀.post
  /-- **No id, no original and no conversation is there twice.** -/
  ids : ((R.result fm hs).map Late.id).Nodup
  originals : ((R.result fm hs).map Late.original).Nodup
  conversations : ((R.result fm hs).map Late.convo).Nodup
  /-- **A post after the 50th place does not come back**, and no repost of the same original stands in for it. -/
  after_fifty : ∀ i w, 50 ≤ i → order[i]? = some w → w.id ∉ (R.result fm hs).map Late.id ∧ w.original ∉ (R.result fm hs).map Late.original
  /-- **An id of which the early filters kept no post is not in the result**, and neither is such an original. That of a removed copy can be, by the copy that they kept. -/
  filtered : (∀ i, i ∉ ws.map Whole.id → i ∉ (R.result fm hs).map Late.id) ∧ ∀ i, i ∉ ws.map Whole.original → i ∉ (R.result fm hs).map Late.original
  /-- A post for the carousel only is not in the result. -/
  carousel_only : ∀ w ∈ final, TopKProof.carouselOnly R.request (whole.post w) = true → w.id ∉ (R.result fm hs).map Late.id

theorem answered {R : Rules F} {fm : FloatModel F} {carousel : Whole F → F} {ws₀ ws final order : List (Whole F)} {hs : List (Late F)} (settled : Settled ws₀ ws)
    (stay : final.map (fun w => w.post.post) = ws.map fun w => w.post.post) (same : order.Perm (rivals whole R.request final))
    (ids : (final.map Whole.id).Nodup) (originals : (final.map Whole.original).Nodup) (order_ids : (order.map Whole.id).Nodup) (order_originals : (order.map Whole.original).Nodup)
    (h : hs.map Late.brief = (chosen whole R.request fm carousel order final).1.map Whole.brief) : Answered fm R carousel ws₀ ws final order hs := by
  have source : ∀ p ∈ R.result fm hs, R.own p = true ∧ ∃ u ∈ order.take 50, Whole.brief u = p.brief ∧ ∃ w ∈ ws, u.post.post = w.post.post ∧ ∃ w₀ ∈ ws₀, w.post = w₀.post := by
    intro p m
    have kept := List.mem_of_mem_take m
    obtain ⟨u, mu, eu⟩ := from_first_fifty h kept
    have mf : u ∈ final := (List.mem_filter.mp (same.mem_iff.mp (List.mem_of_mem_take mu))).1
    have mp : u.post.post ∈ final.map fun w => w.post.post := List.mem_map.mpr ⟨u, mf, rfl⟩
    rw [stay] at mp
    obtain ⟨w, mw, ew⟩ := List.mem_map.mp mp
    obtain ⟨w₀, m₀, -, e₀⟩ := settled.source mw
    exact ⟨(stays_own kept).2, u, mu, eu, w, mw, ew.symm, w₀, m₀, e₀⟩
  have count := LateSelectionProof.no_refill R fm hs
  exact {
    places := h
    length := by rw [count.1, count.2.1]
    nothing_lost := after_perm R fm hs
    source := source
    ids := result_distinct Brief.id h (selected_distinct Whole.id (fun _ => rfl) (fun _ => rfl) same ids)
    originals := result_distinct originalOf h (selected_distinct Whole.original (fun _ => rfl) (fun _ => rfl) same originals)
    conversations := List.Nodup.sublist ((List.take_sublist 35 (R.after fm hs).1).map _) (one_per_convo R fm hs)
    after_fifty := fun _ _ late place => ⟨PhoenixSelectionProof.after_fifty Brief.id h order_ids late place, PhoenixSelectionProof.after_fifty originalOf h order_originals late place⟩
    filtered := by
      refine ⟨fun i out m => ?_, fun i out m => ?_⟩
      · obtain ⟨p, mp, e⟩ := List.mem_map.mp m
        obtain ⟨-, u, -, eu, w, mw, ew, -⟩ := source p mp
        have a : w.id = u.id := (congrArg ColdProof.Post.tweet_id ew).symm
        have b : u.id = p.id := congrArg Brief.id eu
        exact out (List.mem_map.mpr ⟨w, mw, a.trans (b.trans e)⟩)
      · obtain ⟨p, mp, e⟩ := List.mem_map.mp m
        obtain ⟨-, u, -, eu, w, mw, ew, -⟩ := source p mp
        have a : w.original = u.original := (congrArg (fun p : ColdProof.Post F => p.retweeted_tweet_id.getD p.tweet_id) ew).symm
        have b : u.original = p.original := congrArg originalOf eu
        exact out (List.mem_map.mpr ⟨w, mw, a.trans (b.trans e)⟩)
    carousel_only := by
      intro w mw alone m
      obtain ⟨p, mp, e⟩ := List.mem_map.mp m
      exact carousel_only_out h same ids mw alone mp e }
end PhoenixSelectionProof
