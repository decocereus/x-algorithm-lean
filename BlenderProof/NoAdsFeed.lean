import BlenderProof.NoAds
import BlenderProof.KeepsEval

/-!
**A request without ads, the end of `select`.** The feed has only items that the runner knows, `select` counts its posts, and `build_non_selected` reports nothing.
-/
namespace BlenderProof
open Bridge (Rs)
open ServerProof (FeedItem Item Query)
open ForYou
variable {X : Type} (R : Reads X)

/-! ## The finished feed -/

/-- What a feed without ads holds: a post, a frame, or a payload of one of the kinds that `select` inserts. -/
inductive Tidy (R : Reads X) : Val X → Prop
  | post (at_ : Int) (s : Bool) (p : Entry.Post) : Tidy R (placedAt at_ "Item::Post" (.post p) s)
  | frame (at_ : Int) (s : Bool) (f : Entry.Frame) : Tidy R (placedAt at_ "Item::Frame" (.frame f) s)
  | load (at_ : Int) (s : Bool) (k : String) (x : X) (kind : R.kind x = k) (known : k = "Item::Prompt" ∨ k = "Item::WhoToFollow" ∨ k = "Item::VideoCarousel" ∨ k = "Item::PushToHome" ∨ k = "Item::FeedSurvey") :
      Tidy R (placedAt at_ k (.load x) s)

/-- The modules are of their kinds. -/
structure Kinds (R : Reads X) (m : Modules X) : Prop where
  prompts : ∀ x ∈ m.prompts, R.kind x = "Item::Prompt"
  who : ∀ x ∈ m.whoToFollow, R.kind x = "Item::WhoToFollow"
  carousel : ∀ x, m.carousel = some x → R.kind x = "Item::VideoCarousel"
  push : ∀ x, m.push = some x → R.kind x = "Item::PushToHome"
  survey : ∀ x, m.survey = some x → R.kind x = "Item::FeedSurvey"

variable {R}
theorem tidy_put {vs : List (Val X)} (h : ∀ v ∈ vs, Tidy R v) (i : Nat) {v : Val X} (hv : Tidy R v) : ∀ w ∈ putIn i v vs, Tidy R w := by
  intro w m
  unfold putIn at m
  rcases (List.mem_insertIdx (Nat.min_le_right ..)).1 m with rfl | m
  · exact hv
  · exact h w m
theorem tidy_plan {vs : List (Val X)} (h : ∀ v ∈ vs, Tidy R v) (plan) : ∀ w ∈ withPlan plan vs, Tidy R w := by
  unfold withPlan
  suffices ∀ (l : List ((Nat × Entry.Frame) × Nat)) (acc : List (Val X) × Nat), (∀ v ∈ acc.1, Tidy R v) → ∀ w ∈ (l.foldl planStep acc).1, Tidy R w from this _ _ h
  intro l; induction l with
  | nil => intro acc h; exact h
  | cons x l ih =>
    intro acc h
    exact ih _ (tidy_put h (max (x.1.1 + x.2) acc.2) (.frame _ _ _))
theorem tidy_all {m : Modules X} (K : Kinds R m) {vs : List (Val X)} (h : ∀ v ∈ vs, Tidy R v) : ∀ v ∈ addAll m vs, Tidy R v := by
  have h1 : ∀ v ∈ addPrompts m vs, Tidy R v := by
    intro v hv
    simp only [addPrompts, List.mem_append, List.mem_map] at hv
    rcases hv with ⟨x, hx, rfl⟩ | hv
    · exact .load _ _ _ x (K.prompts x hx) (by simp)
    · exact h v hv
  have h2 : ∀ v ∈ addWho m (addPrompts m vs), Tidy R v := by
    unfold addWho; split
    · exact h1
    · next w ws e => exact tidy_put h1 _ (.load _ _ _ w (K.who w (by simp [e])) (by simp))
  have h3 : ∀ v ∈ addCarousel m (addWho m (addPrompts m vs)), Tidy R v := by
    unfold addCarousel; split
    · exact h2
    · next w e => exact tidy_put h2 _ (.load _ _ _ w (K.carousel w e) (by simp))
  have h4 : ∀ v ∈ addPush m (addCarousel m (addWho m (addPrompts m vs))), Tidy R v := by
    unfold addPush; split
    · exact h3
    · next w e =>
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact .load _ _ _ w (K.push w e) (by simp)
      · exact h3 v hv
  have h5 : ∀ v ∈ addFrames m (addPush m (addCarousel m (addWho m (addPrompts m vs)))), Tidy R v := by
    unfold addFrames; split
    · exact h4
    · exact tidy_plan h4 _
  unfold addAll addSurvey; split
  · exact h5
  · next w e => exact tidy_put h5 _ (.load _ _ _ w (K.survey w e) (by simp))
theorem tidy_numbered (ps : List Entry.Post) : ∀ v ∈ (numbered ps : List (Val X)), Tidy R v := by
  intro v hv; simp only [numbered, List.mem_map] at hv; obtain ⟨p, -, rfl⟩ := hv; exact .post ..
theorem numbered_posts (ps : List Entry.Post) : (numbered ps : List (Val X)).filterMap postV = ps := by
  unfold numbered
  rw [List.filterMap_map]
  suffices ∀ k, (ps.zipIdx k).filterMap ((postV : Val X → _) ∘ fun p => placedAt (wrap p.2 32 true) "Item::Post" (.post p.1)) = ps from this 0
  induction ps with
  | nil => intro; rfl
  | cons p ps ih => intro k; simp only [List.zipIdx_cons, List.filterMap_cons, Function.comp, postV]; exact congrArg _ (ih _)

/-- A tidy item is a feed item of the runner. -/
theorem tidy_item {v : Val X} (h : Tidy R v) : ∃ i, asItem R v = some i ∧ postsOf [i] = (postV v).toList := by
  cases h with
  | post a s p => exact ⟨⟨a, .post p⟩, rfl, rfl⟩
  | frame a s f => exact ⟨⟨a, .frame f⟩, rfl, rfl⟩
  | load a s k x kind known => exact ⟨⟨a, .other x⟩, by simp [asItem, kind], rfl⟩
theorem tidy_items {vs : List (Val X)} (h : ∀ v ∈ vs, Tidy R v) : ∃ is, asItems R vs = some is ∧ postsOf is = vs.filterMap postV := by
  induction vs with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons v vs ih =>
    obtain ⟨i, e, p⟩ := tidy_item (h v (by simp))
    obtain ⟨is, es, ps⟩ := ih fun v m => h v (by simp [m])
    refine ⟨i :: is, by simp [asItems, e, es], ?_⟩
    have split : postsOf (i :: is) = postsOf [i] ++ postsOf is := List.filterMap_append (l := [i])
    rw [split, p, ps, List.filterMap_cons]
    cases postV v <;> rfl

/-- Whether the filter of `select` keeps an item that it looks at. -/
def isPost : Val X → Bool
  | .struct _ [_, (_, .some (.con k _))] => k = "Item::Post"
  | _ => false
theorem not_post {k : String} (known : k = "Item::Prompt" ∨ k = "Item::WhoToFollow" ∨ k = "Item::VideoCarousel" ∨ k = "Item::PushToHome" ∨ k = "Item::FeedSurvey") :
    ("Item::Post" = k) = False ∧ (k = "Item::Post") = False := by rcases known with h | h | h | h | h <;> subst h <;> simp
theorem posts_counted {vs : List (Val X)} (h : ∀ v ∈ vs, Tidy R v) : ((borrows vs).filter isPost).length = (vs.filterMap postV).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have ih := ih fun v m => h v (by simp [m])
    have hv := h v (by simp)
    cases hv with
    | post a s p => simpa [borrows, Val.borrow, borrowFields, isPost, postV] using ih
    | frame a s f => simpa [List.filterMap_cons, borrows, Val.borrow, borrowFields, isPost, postV] using ih
    | load a s k x kind known => simpa [List.filterMap_cons, borrows, Val.borrow, borrowFields, isPost, postV, not_post known] using ih

/-! ## The end of `select` -/

theorem borrows_map (vs : List (Val X)) : borrows vs = vs.map Val.borrow := by induction vs <;> simp_all [borrows]

theorem run_and (T : Texts) (ev : Rs → M X (Val X)) (a b) (s : St X) : step T R ev (.and a b) s = (do if ← truth (← ev a) then ev b else pure (.bool false) : M X (Val X)) s := rfl
theorem run_letc (T : Texts) (ev : Rs → M X (Val X)) (p e) (s : St X) : step T R ev (.letc p e) s = (do
    let v ← ev e
    match ← lift (bindPat p v) with
    | .some b => do push b; pure (.bool true)
    | .none => pure (.bool false) : M X (Val X)) s := rfl

/-- The function of the filter. -/
abbrev postTest : Rs := .mtch (.field (.var "i") "item") (.cons (.arm (.call (.path "Some") (.cons (.call (.path "Item::Post") (.cons .wild .nil)) .nil)) .nil (.bool true)) (.cons (.arm .wild .nil (.bool false)) .nil))
theorem tests (n : Nat) (f : Frame X) (s : St X) {v : Val X} (h : Tidy R v) (a k : Nat) (ha : s.length = a) (hk : f.env.length = k) :
    applyTo published R (eval published R (n+6)) (.clo a k (.cons (.var "i") .nil) postTest) [v.borrow] (f :: s) = .ok (.bool (isPost v.borrow)) (f :: s) := by
  rw [run_closure_at R _ _ a k _ _ _ _ _ ha hk]
  obtain ⟨env, type, file⟩ := f
  subst hk
  cases h with
  | post x y p => goes [Nat.add_sub_cancel_left, ↓run_arm, ↓through_struct, ↓run_field, field, fieldOf, borrowFields, anyField, ↓run_bool, leave_free, isPost]
  | frame x y p => goes [Nat.add_sub_cancel_left, ↓run_arm, ↓through_struct, ↓run_field, field, fieldOf, borrowFields, anyField, ↓run_bool, leave_free, isPost]
  | load x y k p kind known =>
    goes [Nat.add_sub_cancel_left, ↓run_arm, ↓through_struct, ↓run_field, field, fieldOf, borrowFields, anyField, ↓run_bool, leave_free, isPost, not_post known]


theorem free_borrows (vs : List (Val X)) : leave (.list (borrows vs) : Val X) = .list (borrows vs) := leave_borrow (.list vs)

theorem run_range (T : Texts) (ev : Rs → M X (Val X)) (a b) (s : St X) (h : (a = Rs.nil) = False) (h' : (b = Rs.nil) = False) : step T R ev (.range a b) s = (do let v ← ev a; let w ← ev b; pure (.con "Range" [v, w]) : M X (Val X)) s := by
  show (if a = .nil then _ else if b = Rs.nil then _ else _ : M X (Val X)) s = _
  rw [ite_eq_right (by simpa using h), ite_eq_right (by simpa using h')]
theorem run_loop0 {α : Type} (body : α → M X Unit) (s : St X) : loop body [] s = .ok .unit s := rfl

/-- The body of the first loop of `build_non_selected`. -/
def leftText : Rs := match Src.buildNonSelected with
  | .fn _ _ _ (.blk (.cons (.forE _ _ b) _)) => b
  | _ => .nil
/-- An item that is no ad changes nothing. -/
theorem no_ad {v : Val X} (h : Tidy R v) (n : Nat) (E : List (String × Val X)) (s : St X) :
    inBlock (do bindTo (.var "item") v.borrow; let _ ← eval published R (n+10) leftText; pure ()) (⟨E, "", "selector"⟩ :: s) = .ok () (⟨E, "", "selector"⟩ :: s) := by
  simp only [leftText, Src.buildNonSelected]
  cases h with
  | post x y p => goes [Nat.add_sub_cancel_left, ↓run_and, ↓run_letc, ↓run_addr, ↓run_look_field, field, fieldOf, borrowFields, anyField, leave_free]
  | frame x y p => goes [Nat.add_sub_cancel_left, ↓run_and, ↓run_letc, ↓run_addr, ↓run_look_field, field, fieldOf, borrowFields, anyField, leave_free]
  | load x y k p kind known =>
    have : ("Item::Ad" = k) = False := by rcases known with h | h | h | h | h <;> subst h <;> simp
    goes [Nat.add_sub_cancel_left, ↓run_and, ↓run_letc, ↓run_addr, ↓run_look_field, field, fieldOf, borrowFields, anyField, leave_free, this]

/-- `build_non_selected` with nothing to report. -/
theorem nothing_left {vs : List (Val X)} (h : ∀ v ∈ vs, Tidy R v) (f : Frame X) (s : St X) (n : Nat) :
    runText (eval published R (n+20)) "" "selector" Src.buildNonSelected [nat 0, .list [], .list (borrows vs)] (f :: s) = .ok (.list []) (f :: s) := by
  have go : ∀ E, loop (fun v => do bindTo (.var "item") v; let _ ← eval published R (n+8+10) leftText; pure ()) (borrows vs) (⟨E, "", "selector"⟩ :: f :: s) = .ok .unit (⟨E, "", "selector"⟩ :: f :: s) := by
    intro E
    refine loop_inv (fun _ => ⟨E, "", "selector"⟩ :: f :: s) rfl ?_ rfl
    intro i a ha
    rw [borrows_map, List.getElem?_map] at ha
    cases hv : vs[i]? with
    | none => simp [hv] at ha
    | some v => rw [hv] at ha; injection ha with ha; subst ha; exact no_ad (h v (List.mem_of_getElem? hv)) (n+8) E (f :: s)
  simp only [leftText, Src.buildNonSelected] at go
  simp only [Src.buildNonSelected]
  blends [free_borrows, go, ↓run_range, ↓run_higher, ↓run_clos, lastFn, higher, ↓run_mapM0, ↓run_loop0, show binary R "+" (nat 0) (nat 0) = .ok (nat 0) from rfl, show upTo 0 0 = ([] : List (Val X)) from rfl,
    show published.function "selector" "Vec::with_capacity" = none from rfl]

variable (R)
set_option maxRecDepth 8000 in
theorem ends (ps : List Entry.Post) (P : Parts X) (v : Val X × Val X × Val X) (vc vc' : Val X) (q : Query X) (cs : Val X) {vs : List (Val X)} (h : ∀ v ∈ vs, Tidy R v)
    (count : (vs.filterMap postV).length = ps.length) (s : St X) (n : Nat) :
    ∃ t, seq (eval published R (n+40)) (selectText 17 4) (holding (after ps P v vc vc' q cs) "BlenderSelector" s vs) = .ok (.struct "SelectResult" [("selected", .list vs), ("non_selected", .list [])]) (t :: s) := by
  have at_build : published.function "selector" "build_non_selected" = some ("selector", Src.buildNonSelected) := rfl
  have left : ∀ f, runText (eval published R (n+38)) "" "selector" Src.buildNonSelected [.int 0 false, .list [], .list (borrows vs)] (f :: s) = .ok (.list []) (f :: s) := fun f => nothing_left h f s (n+18)
  have ones := split_all (f := applyTo published R (eval published R (n+37)) (.clo s.length 19 (.cons (.var "i") .nil) postTest)) (b := isPost) (l := borrows vs)
    (s := holding (after ps P v vc vc' q cs) "BlenderSelector" s vs) (fun w m => by
      rw [borrows_map, List.mem_map] at m
      obtain ⟨v, m, rfl⟩ := m
      rw [borrow_borrow]
      exact tests (n+31) _ s (h v m) _ _ rfl rfl)
  simp only [selectText, statements, bodyOf, Src.select, apart, picked, after, holding] at ones ⊢
  generalize opt (P.push.map .load) = x at ones ⊢
  generalize opt (P.survey.map .load) = y at ones ⊢
  apply Exists.intro
  blends [at_build, ↓run_look_call, ↓run_higher, ↓run_clos, lastFn, higher, ones, free_borrows, posts_counted h, count, Int.sub_self, Int.max_self, left]
  rfl
end BlenderProof
