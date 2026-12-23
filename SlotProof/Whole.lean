import SlotProof.Left

/-!
**`BlenderSelector` with the slot-spread blender and any ads**, from the first statement of `select` to its answer.
-/
namespace SlotProof
open Bridge (Rs)
open ServerProof (FeedItem Item Query)
open BlenderProof ForYou

variable {X : Type} {R : Reads X} {place_ key : X → Int}

theorem shows_tests (n : Nat) (f : Frame X) (s : St X) {v : Val X} (h : Shows R v) (a k : Nat) (ha : s.length = a) (hk : f.env.length = k) :
    applyTo published R (eval published R (n+6)) (.clo a k (.cons (.var "i") .nil) postTest) [v.borrow] (f :: s) = .ok (.bool (isPost v.borrow)) (f :: s) := by
  cases h with
  | tidy t _ => exact tests n f s t a k ha hk
  | ad z sg x kind =>
    rw [BlenderProof.run_closure_at R _ _ a k _ _ _ _ _ ha hk]
    obtain ⟨env, type, file⟩ := f
    subst hk
    simp only [Val.borrow, borrowFields, borrows, bindPats, bindPat]
    blends [↓run_arm, isPost, leave_free, ↓through_struct, ↓run_field, fieldOf, anyField, ↓run_bool, Nat.add_sub_cancel_left]

set_option maxRecDepth 8000 in
theorem ends_with (N : Named R key) (ps : List Entry.Post) (P : Parts X) (ads : List X) (ds : Val X) (v : Val X × Val X × Val X) (vc vc' : Val X) (q : Query X) (cs : Val X) {vs : List (Val X)} (h : ∀ v ∈ vs, Shows R v)
    (hp : ps.length < 2 ^ 61) (ha : ads.length < 2 ^ 61) (s : St X) (n : Nat) :
    ∃ t, seq (eval published R (n+40)) (selectText 17 4) (holding (afterA ps P ads ds v vc vc' q cs) "BlenderSelector" s vs) =
      .ok (.struct "SelectResult" [("selected", .list vs), ("non_selected", .list (List.replicate (ps.length - (vs.filterMap postV).length) blankV ++ (leftOver key ads (vs.filterMap adV)).map adLeft))]) (t :: s) := by
  have at_build : published.function "selector" "build_non_selected" = some ("selector", Src.buildNonSelected) := rfl
  have left := fun f => left_runs N h (ps.length - (vs.filterMap postV).length) ads (by omega) f s (n+8)
  have ones := split_all (f := applyTo published R (eval published R (n+37)) (.clo s.length 19 (.cons (.var "i") .nil) postTest)) (b := isPost) (l := borrows vs)
    (s := holding (afterA ps P ads ds v vc vc' q cs) "BlenderSelector" s vs) (fun w m => by
      rw [borrows_map, List.mem_map] at m
      obtain ⟨v, m, rfl⟩ := m
      rw [borrow_borrow]
      exact shows_tests (n+31) _ s (h v m) _ _ rfl rfl)
  have cut : max ((ps.length : Int) - ((vs.filterMap postV).length : Int)) 0 = ((ps.length - (vs.filterMap postV).length : Nat) : Int) := by omega
  simp only [selectText, statements, bodyOf, Src.select, apartA, pickedA, afterA, holding, nat] at ones left ⊢
  generalize opt (P.push.map .load) = x at ones ⊢
  generalize opt (P.survey.map .load) = y at ones ⊢
  apply Exists.intro
  blends [at_build, ↓BlenderProof.run_look_call, ↓run_higher, ↓run_clos, lastFn, higher, ones, free_borrows, shows_counted h, cut, left]
  rfl

/-! ## The feed of the blender -/

theorem feed_shows {ps : List Entry.Post} {ads : List X} (kinds : ∀ x ∈ ads, R.kind x = "Item::Ad") (org : List Nat) (B : List (Nat × Nat)) : ∀ v ∈ feedV ps ads org B, Shows R v := by
  intro v m
  unfold feedV at m
  split at m
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 m; exact .tidy (.post _ _ _) rfl
  · obtain ⟨p, mp, rfl⟩ := List.mem_map.1 m
    refine shows_shown _ _ fun x e => kinds x ?_
    have := List.fst_mem_of_mem_zipIdx mp
    rw [e] at this
    unfold mix at this
    obtain ⟨c, -, mc⟩ := List.mem_flatMap.1 this
    unfold cell at mc
    rcases List.mem_append.1 mc with mc | mc
    · obtain ⟨y, my, e⟩ := List.mem_map.1 mc
      injection e with e; subst e
      rw [Option.mem_toList, Option.bind_eq_some_iff] at my
      obtain ⟨j, -, hj⟩ := my
      exact List.mem_of_getElem? hj
    · obtain ⟨y, -, e⟩ := List.mem_map.1 mc; cases e

theorem plan_inside {ps : List Entry.Post} {ads : List X} {org B} (P : Plan R ps ads org B) : org.length = ps.length ∧ ∀ o ∈ org, o < ps.length :=
  ⟨by have := P.perm.length_eq; simpa using this, fun o m => List.mem_range.1 (P.perm.mem_iff.1 m)⟩

theorem number_filter {β : Type} (f : Val X → Option β) (g : Shown X → Option β) (same : ∀ z s m, f (shownV z s m) = g m) (l : List (Shown X)) (k : Nat) :
    ((l.zipIdx k).map fun p => shownV p.2 true p.1).filterMap f = l.filterMap g := by
  induction l generalizing k with
  | nil => rfl
  | cons m l ih => rw [List.zipIdx_cons, List.map_cons, List.filterMap_cons, same, ih, List.filterMap_cons]

/-- The posts of a page in the order `org`. -/
def arranged (ps : List Entry.Post) (org : List Nat) : List Entry.Post := org.filterMap (ps[·]?)

theorem arranged_all (ps : List Entry.Post) : arranged ps (List.range ps.length) = ps := by
  unfold arranged
  apply List.ext_getElem?
  intro i
  have : (List.range ps.length).filterMap (ps[·]?) = (List.range ps.length).filterMap (some ∘ fun i => ps.getD i { tweetId := 0 }) := by
    have : ∀ l : List Nat, (∀ i ∈ l, i < ps.length) → l.filterMap (ps[·]?) = l.filterMap (some ∘ fun i => ps.getD i { tweetId := 0 }) := by
      intro l; induction l with
      | nil => intro; rfl
      | cons i l ih => intro h; have := h i (by simp); simp [ih fun j m => h j (by simp [m]), this]
    exact this _ fun i m => List.mem_range.1 m
  rw [this, List.filterMap_eq_map, List.getElem?_map]
  by_cases h : i < ps.length <;> simp [h]
theorem arranged_perm {ps : List Entry.Post} {ads : List X} {org B} (P : Plan R ps ads org B) : (arranged ps org).Perm ps := by
  have := P.perm.filterMap (ps[·]?)
  exact this.trans (by rw [show (List.range ps.length).filterMap (ps[·]?) = ps from arranged_all ps])
theorem arranged_length {ps : List Entry.Post} {ads : List X} {org B} (P : Plan R ps ads org B) : (arranged ps org).length = ps.length := (arranged_perm P).length_eq
theorem arranged_take {ps : List Entry.Post} {org : List Nat} (h : ∀ o ∈ org, o < ps.length) (k : Nat) : arranged ps (org.take k) = (arranged ps org).take k := by
  induction org generalizing k with
  | nil => simp [arranged]
  | cons o org ih => cases k with
    | zero => rfl
    | succ k =>
      have := ih (fun o m => h o (by simp [m])) k
      unfold arranged at this ⊢
      simp [List.getElem?_eq_getElem (h o (by simp)), this]
/-- The post at place `i` of the new order. -/
theorem arranged_at (ps : List Entry.Post) {org : List Nat} (h : ∀ o ∈ org, o < ps.length) (i : Nat) : (arranged ps org)[i]? = org[i]?.bind (ps[·]?) := by
  induction org generalizing i with
  | nil => simp [arranged]
  | cons o org ih =>
    obtain ⟨p, hp⟩ : ∃ p, ps[o]? = some p := ⟨_, List.getElem?_eq_getElem (h o (by simp))⟩
    have : arranged ps (o :: org) = p :: arranged ps org := by unfold arranged; rw [List.filterMap_cons, hp]
    rw [this]
    cases i with
    | zero => simp [hp]
    | succ i => simpa using ih (fun o m => h o (by simp [m])) i
/-- With no ad moved `moved` is 0, and the order is the one that came. -/
theorem unmoved {ps : List Entry.Post} {ads : List X} {org} (P : Plan R ps ads org []) : arranged ps org = ps := by
  have few := P.few
  have : org = List.range ps.length := by
    have len := (plan_inside P).1
    apply List.ext_getElem?
    intro i
    by_cases h : i < org.length
    · have : moved org = 0 := by simpa using few
      unfold moved at this
      have := List.countP_eq_zero.1 this i (List.mem_range.2 h)
      rw [List.getElem?_range (by omega)]; simpa using this
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  rw [this]; exact arranged_all ps

/-- The posts in the returned list. -/
def shownPosts (ps : List Entry.Post) (org : List Nat) (B : List (Nat × Nat)) : List Entry.Post := if B = [] then ps else (arranged ps org).take (35 - B.length)
/-- The ads in the returned list. -/
def shownAds (ads : List X) (B : List (Nat × Nat)) : List X := B.filterMap fun b => ads[b.2]?

theorem feed_posts {ps : List Entry.Post} {ads : List X} {org B} (P : Plan R ps ads org B) : (feedV ps ads org B).filterMap postV = shownPosts ps org B := by
  unfold feedV shownPosts
  split
  · exact numbered_posts ps
  · rw [number_filter postV Shown.post? (fun z s m => by cases m <;> rfl), mix_posts]
    exact arranged_take (plan_inside P).2 _

theorem places_cut {ps : List Entry.Post} {ads : List X} {org B} (P : Plan R ps ads org B) : Places B (org.take (35 - B.length)).length ads.length :=
  ⟨P.places.up, fun b m => ⟨by have := P.places.inside b m; have := P.room b m; rw [List.length_take]; omega, (P.places.inside b m).2⟩⟩

theorem feed_ads {ps : List Entry.Post} {ads : List X} {org B} (P : Plan R ps ads org B) : (feedV ps ads org B).filterMap adV = shownAds ads B := by
  unfold feedV
  split
  · next h => subst h; simp [numbered, List.filterMap_map, Function.comp_def, adV, shownAds]
  · rw [number_filter adV Shown.ad? (fun z s m => by cases m <;> rfl), mix_ads ps ads (places_cut P)]; rfl

theorem shownAds_length {ps : List Entry.Post} {ads : List X} {org B} (P : Plan R ps ads org B) : (shownAds ads B).length = B.length := by
  have := filterMap_inside ads (is := B.map (·.2)) (fun i m => by obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m; exact (P.places.inside b mb).2)
  rw [List.filterMap_map, List.length_map] at this; exact this
theorem picks_sub {α : Type} (l : List α) (is : List Nat) (up : is.Pairwise (· < ·)) (k : Nat) (h : ∀ i ∈ is, k ≤ i) : List.Sublist (is.filterMap (l[·]?)) (l.drop k) := by
  induction is generalizing k with
  | nil => exact List.nil_sublist _
  | cons i is ih =>
    obtain ⟨u1, u2⟩ := List.pairwise_cons.1 up
    have := ih u2 (i+1) (fun j m => u1 j m)
    have hk := h i (by simp)
    rw [List.filterMap_cons]
    by_cases c : i < l.length
    · rw [List.getElem?_eq_getElem c]
      have : List.Sublist (l[i] :: is.filterMap (l[·]?)) (l.drop i) := by rw [List.drop_eq_getElem_cons c]; exact this.cons_cons _
      exact this.trans (by rw [show i = k + (i - k) by omega, ← List.drop_drop]; exact List.drop_sublist ..)
    · rw [List.getElem?_eq_none (by omega)]
      exact this.trans (by rw [List.drop_eq_nil_of_le (by omega)]; exact List.nil_sublist _)
theorem shownAds_sub {ps : List Entry.Post} {ads : List X} {org B} (P : Plan R ps ads org B) : List.Sublist (shownAds ads B) ads := by
  have := picks_sub ads (B.map (·.2)) (by rw [List.pairwise_map]; exact P.places.up.imp fun h => h.2) 0 (by simp)
  rw [List.filterMap_map] at this; exact this
end SlotProof
