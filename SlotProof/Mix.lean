import BlenderProof.NoAdsFeed

/-!
**The feed as posts with ads between them**, and what a cut at a fixed length leaves of it. Nothing here is read from the release.
-/
namespace SlotProof
open BlenderProof ForYou

variable {X : Type}

/-- What a page shows at one position. -/
inductive Shown (X : Type) where
  | post (p : Entry.Post)
  | ad (x : X)
  deriving DecidableEq, Repr

def Shown.post? : Shown X → Option Entry.Post | .post p => some p | .ad _ => none
def Shown.ad? : Shown X → Option X | .ad x => some x | .post _ => none

/-- The ad that goes in front of place `k`. `B` lists a place and an ad for each ad. -/
def adAt (B : List (Nat × Nat)) (k : Nat) : Option Nat := (B.find? (·.1 == k)).map (·.2)

/-- What place `k` of the page adds: its ad, then its post. -/
def cell (ps : List Entry.Post) (ads : List X) (B : List (Nat × Nat)) (c : Nat × Nat) : List (Shown X) :=
  (((adAt B c.2).bind (ads[·]?)).toList.map .ad) ++ (ps[c.1]?).toList.map .post

/-- The posts in the given order, with the ads in front of their places. -/
def mix (ps : List Entry.Post) (ads : List X) (B : List (Nat × Nat)) (order : List Nat) : List (Shown X) := order.zipIdx.flatMap (cell ps ads B)

/-- `B` puts existing ads, each once, in front of different places below `n`. -/
structure Places (B : List (Nat × Nat)) (n ads : Nat) : Prop where
  up : B.Pairwise fun a b => a.1 < b.1 ∧ a.2 < b.2
  inside : ∀ b ∈ B, b.1 < n ∧ b.2 < ads

theorem adAt_some {B : List (Nat × Nat)} (H : B.Pairwise fun a b => a.1 < b.1 ∧ a.2 < b.2) {k j : Nat} : adAt B k = some j ↔ (k, j) ∈ B := by
  induction B with
  | nil => simp [adAt]
  | cons b B ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 H
    obtain ⟨p, q⟩ := b
    unfold adAt at ih ⊢
    rw [List.find?_cons]
    by_cases e : p = k
    · subst e
      simp only [BEq.rfl, Option.map_some, Option.some.injEq, List.mem_cons, Prod.mk.injEq, true_and]
      refine ⟨fun h => .inl h.symm, fun h => h.elim Eq.symm fun m => ?_⟩
      have := h1 _ m; dsimp only at this; omega
    · rw [show ((p, q).1 == k) = false by simpa using e]
      dsimp only; rw [ih h2]
      simp [Ne.symm e]

theorem adAt_none {B : List (Nat × Nat)} {k : Nat} (h : ∀ b ∈ B, b.1 ≠ k) : adAt B k = none := by
  unfold adAt; rw [List.find?_eq_none.2 fun b m => by simpa using h b m]; rfl

theorem mix_append (ps : List Entry.Post) (ads : List X) (B) (a b : List Nat) : mix ps ads B (a ++ b) = mix ps ads B a ++ (b.zipIdx a.length).flatMap (cell ps ads B) := by
  unfold mix; rw [List.zipIdx_append, List.flatMap_append]; simp

theorem mix_next (ps : List Entry.Post) (ads : List X) (B) {order : List Nat} {i o : Nat} (h : order[i]? = some o) :
    mix ps ads B (order.take (i+1)) = mix ps ads B (order.take i) ++ cell ps ads B (o, i) := by
  have hi := (List.getElem?_eq_some_iff.1 h).1
  rw [List.take_add_one, h, Option.toList_some, mix_append, List.length_take, Nat.min_eq_left (by omega)]; simp

/-- **No post is lost or added by mixing, and the order stays.** -/
theorem mix_posts (ps : List Entry.Post) (ads : List X) (B) (order : List Nat) : (mix ps ads B order).filterMap Shown.post? = order.filterMap (ps[·]?) := by
  unfold mix
  suffices ∀ k, ((order.zipIdx k).flatMap (cell ps ads B)).filterMap Shown.post? = order.filterMap (ps[·]?) from this 0
  induction order with
  | nil => intro; rfl
  | cons o order ih =>
    intro k
    rw [List.zipIdx_cons, List.flatMap_cons, List.filterMap_append, ih, List.filterMap_cons]
    unfold cell
    dsimp only
    rw [List.filterMap_append]
    cases (adAt B k).bind (ads[·]?) <;> cases ps[o]? <;> rfl

theorem cell_ads (ps : List Entry.Post) (ads : List X) (B) (c : Nat × Nat) : (cell ps ads B c).filterMap Shown.ad? = ((adAt B c.2).bind (ads[·]?)).toList := by
  unfold cell
  rw [List.filterMap_append]
  cases (adAt B c.2).bind (ads[·]?) <;> cases ps[c.1]? <;> rfl

/-- **Each ad that got a place below the end is in the mix once, in order.** -/
theorem mix_ads (ps : List Entry.Post) (ads : List X) {B : List (Nat × Nat)} {order : List Nat} (H : Places B order.length ads.length) :
    (mix ps ads B order).filterMap Shown.ad? = B.filterMap (fun b => ads[b.2]?) := by
  unfold mix
  suffices ∀ (order : List Nat) (k : Nat) (B' : List (Nat × Nat)), (B'.Pairwise fun a b => a.1 < b.1 ∧ a.2 < b.2) → (∀ b ∈ B', k ≤ b.1 ∧ b.1 < k + order.length ∧ b.2 < ads.length) → (∀ i, k ≤ i → adAt B i = adAt B' i) →
      ((order.zipIdx k).flatMap (cell ps ads B)).filterMap Shown.ad? = B'.filterMap (fun b => ads[b.2]?) from
    this order 0 B H.up (fun b m => by have := H.inside b m; omega) fun _ _ => rfl
  intro order; induction order with
  | nil =>
    intro k B' _ h _
    cases B' with
    | nil => rfl
    | cons b B' => have := h b (by simp); simp at this; omega
  | cons o order ih =>
    intro k B' up inside same
    rw [List.zipIdx_cons, List.flatMap_cons, List.filterMap_append, cell_ads, same k (Nat.le_refl _)]
    cases B' with
    | nil => rw [ih (k+1) [] .nil (by simp) fun i h => same i (by omega)]; rfl
    | cons b B' =>
      obtain ⟨u1, u2⟩ := List.pairwise_cons.1 up
      have ib := inside b (by simp)
      by_cases e : b.1 = k
      · have : adAt (b :: B') k = some b.2 := (adAt_some up).2 (by rw [← e]; simp)
        rw [this, List.filterMap_cons, Option.bind_some, List.getElem?_eq_getElem ib.2.2]
        rw [ih (k+1) B' u2 (fun c m => by have := inside c (by simp [m]); have := u1 c m; simp only [List.length_cons] at *; omega) fun i h => by
          rw [same i (by omega)]; unfold adAt; rw [List.find?_cons, show (b.1 == i) = false by simp; omega]]
        rfl
      · have far : ∀ c ∈ b :: B', k + 1 ≤ c.1 := by
          intro c m
          rcases List.mem_cons.1 m with rfl | m
          · omega
          · have := u1 c m; omega
        rw [adAt_none fun c m => by have := far c m; omega]
        rw [ih (k+1) (b :: B') up (fun c m => by have := inside c m; have := far c m; simp only [List.length_cons] at *; omega) fun i h => same i (by omega)]
        rfl

theorem shown_length (l : List (Shown X)) : l.length = (l.filterMap Shown.post?).length + (l.filterMap Shown.ad?).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | post p => simp only [List.filterMap_cons, Shown.post?, Shown.ad?, List.length_cons]; omega
    | ad x => simp only [List.filterMap_cons, Shown.post?, Shown.ad?, List.length_cons]; omega

theorem filterMap_inside {α : Type} (l : List α) {is : List Nat} (h : ∀ i ∈ is, i < l.length) : (is.filterMap (l[·]?)).length = is.length := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [List.filterMap_cons, List.getElem?_eq_getElem (h i (by simp))]; simp [ih fun i m => h i (by simp [m])]

theorem mix_length {ps : List Entry.Post} {ads : List X} {B : List (Nat × Nat)} {order : List Nat} (H : Places B order.length ads.length) (h : ∀ o ∈ order, o < ps.length) :
    (mix ps ads B order).length = order.length + B.length := by
  rw [shown_length, mix_posts, mix_ads ps ads H, filterMap_inside _ h]
  have := filterMap_inside ads (is := B.map (·.2)) (fun i m => by obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m; exact (H.inside b mb).2)
  rw [List.filterMap_map, List.length_map] at this
  rw [← this]; rfl

/-- **The cut.** If all ads go in front of the first `L - |B|` posts, a cut at `L` keeps each ad and exactly the first `L - |B|` posts. -/
theorem mix_cut {ps : List Entry.Post} {ads : List X} {B : List (Nat × Nat)} {order : List Nat} {L : Nat} (H : Places B order.length ads.length) (h : ∀ o ∈ order, o < ps.length)
    (early : ∀ b ∈ B, b.1 < L - B.length) (some_ : B.length ≤ L) :
    (mix ps ads B order).take L = mix ps ads B (order.take (L - B.length)) ∧ (mix ps ads B order).drop L = ((order.drop (L - B.length)).filterMap (ps[·]?)).map .post := by
  have e := mix_append ps ads B (order.take (L - B.length)) (order.drop (L - B.length))
  rw [List.take_append_drop] at e
  have H' : Places B (order.take (L - B.length)).length ads.length := ⟨H.up, fun b m => ⟨by rw [List.length_take]; have := early b m; have := (H.inside b m).1; omega, (H.inside b m).2⟩⟩
  have l := mix_length (ps := ps) H' fun o m => h o (List.mem_of_mem_take m)
  have rest : ((order.drop (L - B.length)).zipIdx (order.take (L - B.length)).length).flatMap (cell ps ads B) = ((order.drop (L - B.length)).filterMap (ps[·]?)).map .post := by
    suffices ∀ (r : List Nat) (k : Nat), (∀ b ∈ B, b.1 < k) → (r.zipIdx k).flatMap (cell ps ads B) = (r.filterMap (ps[·]?)).map .post from this _ _ fun b m => (H'.inside b m).1
    intro r; induction r with
    | nil => intros; rfl
    | cons o r ih =>
      intro k hk
      rw [List.zipIdx_cons, List.flatMap_cons, ih (k+1) fun b m => Nat.lt_succ_of_lt (hk b m), List.filterMap_cons]
      unfold cell; dsimp only
      rw [adAt_none fun b m => by have := hk b m; omega]
      cases ps[o]? <;> rfl
  rw [e, rest]
  by_cases c : order.length ≤ L - B.length
  · rw [List.drop_eq_nil_of_le c, List.take_of_length_le c] at *
    simp only [List.filterMap_nil, List.map_nil, List.append_nil]
    exact ⟨List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega)⟩
  · have l' : (mix ps ads B (order.take (L - B.length))).length = L := by rw [l, List.length_take]; omega
    exact ⟨List.take_left' l', List.drop_left' l'⟩

/-- Its last item is a post. -/
theorem mix_last {ps : List Entry.Post} {ads : List X} {B : List (Nat × Nat)} {order : List Nat} (h : ∀ o ∈ order, o < ps.length) (x : X) : (mix ps ads B order).getLast? ≠ some (.ad x) := by
  rcases List.eq_nil_or_concat order with rfl | ⟨a, o, rfl⟩
  · simp [mix]
  · rw [List.concat_eq_append, mix_append]
    have := h o (by simp)
    simp [cell, List.getElem?_eq_getElem this]

end SlotProof
