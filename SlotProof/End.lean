import SlotProof.Select

/-!
**The end of `select`, for a feed with ads.** The posts of the feed are counted, and `build_non_selected` reports a blank post for each post that is gone and each ad that is not in the feed.
-/
namespace SlotProof
open Bridge (Rs)
open ServerProof (FeedItem Item Query)
open BlenderProof ForYou

variable {X : Type} {R : Reads X}

/-! ## The insertions -/

/-- `vs` with items put in that have the property `Q`. -/
inductive Grown (Q : Val X → Prop) (vs : List (Val X)) : List (Val X) → Prop
  | same : Grown Q vs vs
  | put {ws : List (Val X)} {i : Nat} {v : Val X} (h : Grown Q vs ws) (hi : i ≤ ws.length) (hv : Q v) : Grown Q vs (ws.insertIdx i v)

theorem Grown.mem {Q : Val X → Prop} {vs ws : List (Val X)} (h : Grown Q vs ws) : ∀ v ∈ ws, v ∈ vs ∨ Q v := by
  induction h with
  | same => exact fun v m => .inl m
  | put _ hi hv ih => intro w m; rcases (List.mem_insertIdx hi).1 m with rfl | m; exact .inr hv; exact ih w m
theorem Grown.filter {β : Type} {Q : Val X → Prop} (f : Val X → Option β) (none_ : ∀ v, Q v → f v = none) {vs ws : List (Val X)} (h : Grown Q vs ws) : ws.filterMap f = vs.filterMap f := by
  induction h with
  | same => rfl
  | @put ws i v gr hi hv ih =>
    rw [← ih]; clear ih hi gr
    induction ws generalizing i with
    | nil => cases i <;> simp [none_ v hv]
    | cons w ws ih => cases i with
      | zero => simp [none_ v hv]
      | succ i => simp only [List.insertIdx_succ_cons, List.filterMap_cons, ih]

/-- The ad of a feed item. -/
def adV : Val X → Option X
  | .struct _ [_, (_, .some (.con k [.load x]))] => if k = "Item::Ad" then some x else none
  | _ => none

/-- An item that `select` puts in: no post and no ad. -/
def IsModule (R : Reads X) (v : Val X) : Prop := Tidy R v ∧ adV v = none ∧ postV v = none
theorem is_load {k : String} {x : X} (kind : R.kind x = k) (known : k = "Item::Prompt" ∨ k = "Item::WhoToFollow" ∨ k = "Item::VideoCarousel" ∨ k = "Item::PushToHome" ∨ k = "Item::FeedSurvey") (z : Int) (s : Bool) :
    IsModule R (placedAt z k (.load x) s) := by
  refine ⟨.load z s k x kind known, ?_, rfl⟩
  have : ¬ k = "Item::Ad" := by rcases known with h | h | h | h | h <;> subst h <;> decide
  simp [adV, this]

theorem grown_put {Q : Val X → Prop} {vs ws : List (Val X)} (h : Grown Q vs ws) (i : Nat) {v : Val X} (hv : Q v) : Grown Q vs (putIn i v ws) := h.put (Nat.min_le_right ..) hv

theorem grows {m : Modules X} (K : Kinds R m) (vs : List (Val X)) : Grown (IsModule R) vs (addAll m vs) := by
  have h1 : Grown (IsModule R) vs (addPrompts m vs) := by
    unfold addPrompts
    have := K.prompts
    generalize m.prompts = l at this
    induction l with
    | nil => exact .same
    | cons x l ih => exact (ih fun y m => this y (by simp [m])).put (i := 0) (Nat.zero_le _) (is_load (this x (by simp)) (by simp) _ _)
  have h2 : Grown (IsModule R) vs (addWho m (addPrompts m vs)) := by
    unfold addWho; split
    · exact h1
    · next w ws e => exact grown_put h1 _ (is_load (K.who w (by simp [e])) (by simp) _ _)
  have h3 : Grown (IsModule R) vs (addCarousel m (addWho m (addPrompts m vs))) := by
    unfold addCarousel; split
    · exact h2
    · next w e => exact grown_put h2 _ (is_load (K.carousel w e) (by simp) _ _)
  have h4 : Grown (IsModule R) vs (addPush m (addCarousel m (addWho m (addPrompts m vs)))) := by
    unfold addPush; split
    · exact h3
    · next w e => exact h3.put (i := 0) (Nat.zero_le _) (is_load (K.push w e) (by simp) _ _)
  have h5 : Grown (IsModule R) vs (addFrames m (addPush m (addCarousel m (addWho m (addPrompts m vs))))) := by
    unfold addFrames; split
    · exact h4
    · unfold withPlan
      generalize (List.zipIdx _) = l
      suffices ∀ acc : List (Val X) × Nat, Grown (IsModule R) vs acc.1 → Grown (IsModule R) vs (l.foldl planStep acc).1 from this _ h4
      induction l with
      | nil => exact fun _ h => h
      | cons x l ih => exact fun acc h => ih _ (h.put (Nat.min_le_right ..) ⟨.frame _ _ _, rfl, rfl⟩)
  unfold addAll addSurvey; split
  · exact h5
  · next w e => exact grown_put h5 _ (is_load (K.survey w e) (by simp) _ _)

/-! ## A feed with ads -/

/-- What a feed with ads holds. -/
inductive Shows (R : Reads X) : Val X → Prop
  | tidy {v : Val X} (h : Tidy R v) (no : adV v = none) : Shows R v
  | ad (z : Int) (s : Bool) (x : X) (kind : R.kind x = "Item::Ad") : Shows R (placedAt z "Item::Ad" (.load x) s)

theorem shows_shown (z : Int) (s : Bool) {m : Shown X} (h : ∀ x, m = .ad x → R.kind x = "Item::Ad") : Shows R (shownV z s m) := by
  cases m with
  | post p => exact .tidy (.post z s p) rfl
  | ad x => exact .ad z s x (h x rfl)

/-- The ads of a list of feed items of the runner. -/
def adsOf (R : Reads X) (is : List (FeedItem X)) : List X := is.filterMap fun i => match i.item with | .other x => if R.kind x = "Item::Ad" then some x else none | _ => none

theorem shows_items {vs : List (Val X)} (h : ∀ v ∈ vs, Shows R v) : ∃ is, asItems R vs = some is ∧ postsOf is = vs.filterMap postV ∧ adsOf R is = vs.filterMap adV := by
  induction vs with
  | nil => exact ⟨[], rfl, rfl, rfl⟩
  | cons v vs ih =>
    obtain ⟨is, es, ps, as⟩ := ih fun v m => h v (by simp [m])
    have one : ∃ i, asItem R v = some i ∧ postsOf [i] = (postV v).toList ∧ adsOf R [i] = (adV v).toList := by
      cases h v (by simp) with
      | ad z s x kind => exact ⟨⟨z, .other x⟩, by simp [asItem, kind], rfl, by simp [adsOf, kind, adV]⟩
      | tidy t no =>
        rw [no]
        cases t with
        | post a s p => exact ⟨⟨a, .post p⟩, rfl, rfl, rfl⟩
        | frame a s f => exact ⟨⟨a, .frame f⟩, rfl, rfl, rfl⟩
        | load a s k x kind known =>
          refine ⟨⟨a, .other x⟩, by simp [asItem, kind], rfl, ?_⟩
          have : ¬ k = "Item::Ad" := by rcases known with h | h | h | h | h <;> subst h <;> decide
          simp [adsOf, kind, this]
    obtain ⟨i, e, p, a⟩ := one
    refine ⟨i :: is, by simp [asItems, e, es], ?_, ?_⟩
    · have split : postsOf (i :: is) = postsOf [i] ++ postsOf is := List.filterMap_append (l := [i])
      rw [split, p, ps, List.filterMap_cons]; cases postV v <;> rfl
    · have split : adsOf R (i :: is) = adsOf R [i] ++ adsOf R is := List.filterMap_append (l := [i])
      rw [split, a, as, List.filterMap_cons]; cases adV v <;> rfl

theorem shows_counted {vs : List (Val X)} (h : ∀ v ∈ vs, Shows R v) : ((borrows vs).filter isPost).length = (vs.filterMap postV).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have ih := ih fun v m => h v (by simp [m])
    cases h v (by simp) with
    | ad z s x kind => simpa [List.filterMap_cons, borrows, Val.borrow, borrowFields, isPost, postV] using ih
    | tidy t _ =>
      have := posts_counted (vs := [v]) (by simpa using t)
      cases hp : postV v <;> cases hi : isPost v.borrow <;> simp [borrows, hp, hi] at this ih ⊢ <;> exact ih

/-- What `build_non_selected` keeps of the ads: for each ad in the feed it takes away the first with the same `impression_id`. -/
def leftOver (key : X → Int) (ads shown : List X) : List X := shown.foldl (fun l a => l.eraseP fun d => key d == key a) ads

theorem leftOver_sub (key : X → Int) (ads shown : List X) : List.Sublist (leftOver key ads shown) ads := by
  induction shown generalizing ads with
  | nil => exact .refl _
  | cons a shown ih => exact (ih _).trans List.eraseP_sublist

theorem leftOver_length (key : X → Int) {ads shown : List X} (h : List.Sublist shown ads) : (leftOver key ads shown).length + shown.length = ads.length := by
  suffices ∀ (shown ads : List X), (∀ k, (shown.map key).count k ≤ (ads.map key).count k) → (leftOver key ads shown).length + shown.length = ads.length from
    this _ _ fun k => (h.map key).count_le k
  intro shown; induction shown with
  | nil => intro ads _; rfl
  | cons a shown ih =>
    intro ads h
    have ha := h (key a)
    simp only [List.map_cons, List.count_cons_self] at ha
    obtain ⟨b, hb, e⟩ := List.mem_map.1 (List.count_pos_iff.1 (show 0 < (ads.map key).count (key a) by omega))
    have cut : ((ads.eraseP fun d => key d == key a).map key) = (ads.map key).erase (key a) := by
      rw [List.erase_eq_eraseP', List.eraseP_map]; rfl
    have l1 := List.length_eraseP_of_mem (p := fun d => key d == key a) hb (by simpa using e)
    have pos := List.length_pos_of_mem hb
    have := ih (ads.eraseP fun d => key d == key a) fun k => by
      rw [cut]
      have := h k
      by_cases c : k = key a
      · subst c; rw [List.count_erase_self]; omega
      · rw [List.count_erase_of_ne c]; rwa [List.map_cons, List.count_cons_of_ne (Ne.symm c)] at this
    show (leftOver key (ads.eraseP fun d => key d == key a) shown).length + _ = _
    simp only [List.length_cons]; omega
end SlotProof
