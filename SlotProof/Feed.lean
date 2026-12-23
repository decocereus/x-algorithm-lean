import SlotProof.Run

/-!
**What a plan of the slot-spread blender means for the list that the selector returns.** The code calls that list the feed, and what is in it shown. It says nothing about a screen. How many posts stay, how many ads there can be, and what stands next to an ad.
-/
namespace SlotProof
open Bridge (Rs)
open ServerProof (FeedItem Item Query)
open BlenderProof ForYou

variable {X : Type} {R : Reads X} {ps : List Entry.Post} {ads : List X} {org : List Nat} {B : List (Nat × Nat)}

/-! ## Counts -/

theorem steps_up (B : List (Nat × Nat)) (k : Nat) (gaps : B.Pairwise fun a b => a.1 + 3 ≤ b.1) (from_ : ∀ b ∈ B, k ≤ b.1) (T : Nat) (to : ∀ b ∈ B, b.1 < T) (some_ : B ≠ []) : k + 3 * (B.length - 1) < T := by
  induction B generalizing k with
  | nil => exact absurd rfl some_
  | cons b B ih =>
    obtain ⟨g1, g2⟩ := List.pairwise_cons.1 gaps
    have h1 := from_ b (by simp)
    cases B with
    | nil => have := to b (by simp); simpa using by omega
    | cons c B =>
      have := ih (k+3) g2 (fun d m => by have := g1 d m; omega) (fun d m => to d (by simp [m])) (by simp)
      simp only [List.length_cons] at this ⊢; omega

/-- **At most nine ads.** -/
theorem Plan.nine (P : Plan R ps ads org B) : B.length ≤ 9 := by
  by_cases h : B = []
  · subst h; simp
  · have := steps_up B 1 P.gaps (fun b m => (P.room b m).1) _ (fun b m => (P.room b m).2) h
    omega

/-- **The number of posts.** -/
theorem shownPosts_length (P : Plan R ps ads org B) : (shownPosts ps org B).length = if B = [] then ps.length else min ps.length (35 - B.length) := by
  unfold shownPosts; split
  · rfl
  · rw [List.length_take, arranged_length P, Nat.min_comm]

/-! ## Neighbours -/

/-- An ad of the mix stands after `b.1` posts for its place `b`, and a post comes right after it. -/
theorem mix_ad_at (order : List Nat) (h : ∀ o ∈ order, o < ps.length) (k : Nat) (up : B.Pairwise fun a b => a.1 < b.1 ∧ a.2 < b.2) {a c : List (Shown X)} {x : X} (e : (order.zipIdx k).flatMap (cell ps ads B) = a ++ .ad x :: c) :
    (∃ b ∈ B, b.1 = k + (a.filterMap Shown.post?).length ∧ ads[b.2]? = some x) ∧ ∃ p c', c = .post p :: c' := by
  induction order generalizing k a with
  | nil => simp at e
  | cons o order ih =>
    rw [List.zipIdx_cons, List.flatMap_cons] at e
    obtain ⟨p0, hp⟩ : ∃ p, ps[o]? = some p := ⟨_, List.getElem?_eq_getElem (h o (by simp))⟩
    have h' : ∀ o ∈ order, o < ps.length := fun o m => h o (by simp [m])
    have rest : ∀ a' : List (Shown X), (order.zipIdx (k+1)).flatMap (cell ps ads B) = a' ++ .ad x :: c → (∃ b ∈ B, b.1 = k + (a'.filterMap Shown.post?).length + 1 ∧ ads[b.2]? = some x) ∧ ∃ p c', c = .post p :: c' := by
      intro a' e'
      obtain ⟨⟨b, m, hb, hx⟩, q⟩ := ih h' (k+1) e'
      exact ⟨⟨b, m, by omega, hx⟩, q⟩
    have after : ∀ a', (.post p0 : Shown X) :: (order.zipIdx (k+1)).flatMap (cell ps ads B) = a' ++ .ad x :: c → (∃ b ∈ B, b.1 = k + (a'.filterMap Shown.post?).length ∧ ads[b.2]? = some x) ∧ ∃ p c', c = .post p :: c' := by
      intro a' e'
      cases a' with
      | nil => simp at e'
      | cons m a' =>
        rw [List.cons_append] at e'
        injection e' with e1 e2
        subst e1
        obtain ⟨⟨b, m, hb, hx⟩, q⟩ := rest a' e2
        exact ⟨⟨b, m, by simp only [List.filterMap_cons, Shown.post?, List.length_cons]; omega, hx⟩, q⟩
    unfold cell at e
    dsimp only at e
    rw [hp] at e
    cases hj : adAt B k with
    | none => rw [hj] at e; exact after a e
    | some j =>
      rw [hj, Option.bind_some] at e
      cases hx : ads[j]? with
      | none => rw [hx] at e; exact after a e
      | some y =>
        rw [hx] at e
        change (.ad y : Shown X) :: .post p0 :: _ = _ at e
        cases a with
        | nil =>
          rw [List.nil_append] at e
          injection e with e1 e2
          injection e1 with e1; subst e1
          exact ⟨⟨(k, j), (adAt_some up).1 hj, rfl, hx⟩, _, _, e2.symm⟩
        | cons m a =>
          rw [List.cons_append] at e
          injection e with e1 e2
          subst e1
          obtain ⟨⟨b, m, hb, hx⟩, q⟩ := after a e2
          exact ⟨⟨b, m, by simpa only [List.filterMap_cons, Shown.post?] using hb, hx⟩, q⟩

/-- The posts and ads of the list that the selector returns. -/
def pageOf (ps : List Entry.Post) (ads : List X) (org : List Nat) (B : List (Nat × Nat)) : List (Shown X) := if B = [] then ps.map .post else mix ps ads B (org.take (35 - B.length))

/-- **Around an ad.** A post directly before it, a post directly after it, and at least three posts between two ads. -/
structure Spaced (l : List (Shown X)) : Prop where
  before : ∀ a x c, l = a ++ .ad x :: c → ∃ a' p, a = a' ++ [.post p]
  behind : ∀ a x c, l = a ++ .ad x :: c → ∃ p c', c = .post p :: c'
  between : ∀ a x b y c, l = a ++ .ad x :: (b ++ .ad y :: c) → 3 ≤ (b.filterMap Shown.post?).length

theorem Plan.spaced (P : Plan R ps ads org B) : Spaced (pageOf ps ads org B) := by
  unfold pageOf; split
  · have no : ∀ a (x : X) c, ps.map Shown.post ≠ a ++ .ad x :: c := by
      intro a x c e
      have : Shown.ad x ∈ ps.map (Shown.post (X := X)) := by rw [e]; simp
      obtain ⟨p, -, h⟩ := List.mem_map.1 this; cases h
    exact ⟨fun a x c e => (no _ _ _ e).elim, fun a x c e => (no _ _ _ e).elim, fun a x b y c e => (no _ _ _ e).elim⟩
  · have at_ := fun {a c : List (Shown X)} {x : X} (e : mix ps ads B (org.take (35 - B.length)) = a ++ .ad x :: c) => mix_ad_at (org.take (35 - B.length)) (fun o m => (plan_inside P).2 o (List.mem_of_mem_take m)) 0 P.places.up e
    refine ⟨fun a x c e => ?_, fun a x c e => (at_ e).2, fun a x b y c e => ?_⟩
    · obtain ⟨⟨b, m, hb, -⟩, -⟩ := at_ e
      have := (P.room b m).1
      rcases List.eq_nil_or_concat a with rfl | ⟨a', s, rfl⟩
      · simp at hb; omega
      · cases s with
        | post p => exact ⟨a', p, by simp⟩
        | ad y =>
          rw [List.concat_eq_append, List.append_assoc] at e
          obtain ⟨-, p, c', h⟩ := at_ e; cases h
    · obtain ⟨⟨b1, m1, h1, -⟩, p, c', first⟩ := at_ e
      have e2 : mix ps ads B (org.take (35 - B.length)) = (a ++ .ad x :: b) ++ .ad y :: c := by rw [e]; simp
      obtain ⟨⟨b2, m2, h2, -⟩, -⟩ := at_ e2
      cases b with
      | nil => cases first
      | cons s b =>
        rw [List.cons_append] at first; injection first with f1 _; subst f1
        rw [List.filterMap_append, List.length_append, List.filterMap_cons] at h2
        simp only [Shown.post?, List.filterMap_cons, List.length_cons] at h1 h2 ⊢
        have : b1.1 + 3 ≤ b2.1 := by
          rcases List.mem_iff_getElem.1 m1 with ⟨i, hi, rfl⟩
          rcases List.mem_iff_getElem.1 m2 with ⟨j, hj, rfl⟩
          rcases Nat.lt_trichotomy i j with c | c | c
          · exact List.pairwise_iff_getElem.1 P.gaps i j hi hj c
          · subst c; omega
          · have := List.pairwise_iff_getElem.1 P.gaps j i hj hi c; omega
        omega

/-- **Each ad stands between two posts that X's `fit` allows next to it.** `Beside` is that answer. -/
def Allowed (R : Reads X) (l : List (Shown X)) : Prop := ∀ a x c, l = a ++ .ad x :: c → ∃ a' p q c', a = a' ++ [.post p] ∧ c = .post q :: c' ∧ Beside R x p ∧ Beside R x q

theorem Plan.allowed (P : Plan R ps ads org B) : Allowed R (pageOf ps ads org B) := by
  intro a x c e
  obtain ⟨a', p, rfl⟩ := P.spaced.before a x c e
  obtain ⟨q, c', rfl⟩ := P.spaced.behind _ x c e
  refine ⟨a', p, q, c', rfl, rfl, ?_⟩
  unfold pageOf at e
  split at e
  · have : Shown.ad x ∈ ps.map (Shown.post (X := X)) := by rw [e]; simp
    obtain ⟨p, -, h⟩ := List.mem_map.1 this; cases h
  · have inside := (plan_inside P).2
    obtain ⟨⟨b, m, hb, hx⟩, -⟩ := mix_ad_at (org.take (35 - B.length)) (fun o m => inside o (List.mem_of_mem_take m)) 0 P.places.up e
    have room := (P.room b m).2
    have posts := mix_posts ps ads B (org.take (35 - B.length))
    rw [e, show (org.take (35 - B.length)).filterMap (ps[·]?) = (arranged ps org).take (35 - B.length) from arranged_take inside _] at posts
    simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, Shown.post?, List.append_assoc, List.cons_append, List.nil_append, List.length_append, List.length_singleton] at posts hb
    have at_ : ∀ i, i < 35 - B.length → (a'.filterMap Shown.post? ++ p :: q :: c'.filterMap Shown.post?)[i]? = org[i]?.bind (ps[·]?) := fun i h => by
      rw [posts, List.getElem?_take_of_lt h]; exact arranged_at ps inside i
    obtain ⟨x', hx', f⟩ := P.fits b m
    rw [hx] at hx'; injection hx' with hx'; subst hx'
    have one : ∀ i s, i < 35 - B.length → (i + 1 = b.1 ∨ i = b.1) → (a'.filterMap Shown.post? ++ p :: q :: c'.filterMap Shown.post?)[i]? = some s → Beside R x s := fun i s h hi hs => by
      obtain ⟨o, p', ho, hp, ok⟩ := f i hi
      rw [at_ i h, ho, Option.bind_some, hp] at hs; injection hs with hs; exact hs ▸ ok
    exact ⟨one (a'.filterMap Shown.post?).length p (by omega) (.inl (by omega)) (by simp), one ((a'.filterMap Shown.post?).length + 1) q (by omega) (.inr (by omega)) (by simp)⟩

/-! ## From the values to the items -/

/-- The post or ad of an item. -/
def shownOf (R : Reads X) (i : FeedItem X) : Option (Shown X) := match i.item with
  | .post p => some (.post p) | .other x => if R.kind x = "Item::Ad" then some (.ad x) else none | _ => none
def shownIn : Val X → Option (Shown X)
  | .struct _ [_, (_, .some (.con _ [.post p]))] => some (.post p)
  | .struct _ [_, (_, .some (.con k [.load x]))] => if k = "Item::Ad" then some (.ad x) else none
  | _ => none

theorem shown_same {vs : List (Val X)} (h : ∀ v ∈ vs, Shows R v) {is} (e : asItems R vs = some is) : is.filterMap (shownOf R) = vs.filterMap shownIn := by
  induction vs generalizing is with
  | nil => injection e with e; subst e; rfl
  | cons v vs ih =>
    have one : ∃ i, asItem R v = some i ∧ shownOf R i = shownIn v := by
      cases h v (by simp) with
      | ad z s x kind => exact ⟨⟨z, .other x⟩, by simp [asItem, kind], by simp [shownOf, shownIn, kind]⟩
      | tidy t no =>
        cases t with
        | post a s p => exact ⟨⟨a, .post p⟩, rfl, rfl⟩
        | frame a s f => exact ⟨⟨a, .frame f⟩, rfl, rfl⟩
        | load a s k x kind known =>
          have : ¬ k = "Item::Ad" := by rcases known with h | h | h | h | h <;> subst h <;> decide
          exact ⟨⟨a, .other x⟩, by simp [asItem, kind], by simp [shownOf, shownIn, kind, this]⟩
    obtain ⟨i, e1, e2⟩ := one
    unfold asItems at e
    rw [e1] at e
    cases hs : asItems R vs with
    | none => simp [hs] at e
    | some js =>
      rw [hs] at e; injection e with e; subst e
      rw [List.filterMap_cons, List.filterMap_cons, e2, ih (fun v m => h v (by simp [m])) hs]

theorem shown_page (ps : List Entry.Post) (ads : List X) (org B) : (feedV ps ads org B).filterMap shownIn = pageOf ps ads org B := by
  unfold feedV pageOf; split
  · unfold numbered
    suffices ∀ k, ((ps.zipIdx k).map fun p => placedAt (wrap p.2 32 true) "Item::Post" (.post p.1)).filterMap (shownIn : Val X → _) = ps.map .post from this 0
    induction ps with
    | nil => intro; rfl
    | cons p ps ih => intro k; rw [List.zipIdx_cons, List.map_cons, List.filterMap_cons]; exact congrArg _ (ih _)
  · rw [number_filter shownIn some (fun z s m => by cases m <;> rfl), List.filterMap_some]

theorem module_hidden {v : Val X} (h : IsModule R v) : shownIn v = none := by
  obtain ⟨t, a, p⟩ := h
  cases t with
  | post => cases p
  | frame => rfl
  | load z s k x kind known =>
    have : ¬ k = "Item::Ad" := by rcases known with h | h | h | h | h <;> subst h <;> decide
    simp [shownIn, this]
end SlotProof
