import BlenderProof.Places

/-!
**What the insertions do to the blended feed**, for the six calls in the text of `BlenderSelector::select`, one after the other.
-/
namespace BlenderProof
open Bridge (Rs)
open ServerProof (Query)
open ForYou

variable {X : Type}

/-- The statements of a block, without the first `k`, up to `m` of them. -/
def statements : Nat → Nat → Rs → Rs
  | 0, 0, _ => .nil
  | 0, m+1, .cons e r => .cons e (statements 0 m r)
  | k+1, m, .cons _ r => statements k m r
  | _, _, _ => .nil
def bodyOf : Rs → Rs | .fn _ _ _ (.blk b) => b | _ => .nil

/-- From `insert_prompts` to `insert_feed_survey`, as in the text of `select`. -/
def insertions : Rs := statements 11 6 (bodyOf Src.select)

/-- The six calls, in this order. -/
theorem insertions_are : insertions =
    let call (f : String) (as : Rs) : Rs := .semi (.call (.var f) (.cons (.addrMut (.var "blended")) as))
    .cons (call "insert_prompts" (.cons (.var "prompts") .nil)) <|
    .cons (call "insert_who_to_follow" (.cons (.var "wtf_modules") .nil)) <|
    .cons (call "insert_video_carousel" (.cons (.var "video_carousel") (.cons
      (.cast (.mcall (.field (.var "query") "params") "get" .nil (.cons (.path "VideoCarouselPosition") .nil)) (.ty "usize" .nil)) .nil))) <|
    .cons (call "pin_push_to_home" (.cons (.var "push_to_home") .nil)) <|
    .cons (call "insert_frames" (.cons (.var "frames") .nil)) <|
    .cons (call "insert_feed_survey" (.cons (.var "feed_survey") .nil)) .nil := by decide +kernel

/-- One block after another. -/
def chain : Rs → Rs → Rs | .cons e r, s => .cons e (chain r s) | _, s => s

/-- **They stand between the call of the ads blender and the count of the posts.** Eleven statements come before them, and four after. -/
theorem insertions_in_select : bodyOf Src.select = chain (statements 0 11 (bodyOf Src.select)) (chain insertions (statements 17 4 (bodyOf Src.select))) := by decide +kernel

/-- What `partition_feed_items` put aside, and the answers from outside that the insertions use. -/
structure Modules (X : Type) where
  prompts : List X
  whoToFollow : List X
  carousel : Option X
  /-- `VideoCarouselPosition` -/
  carouselPosition : Nat
  push : Option X
  frames : List Entry.Frame
  /-- What `frames::plan` answers for a feed of this length. -/
  plan : Nat → List (Nat × Entry.Frame)
  survey : Option X

section
variable (m : Modules X) (vs : List (Val X))
/-- Put `v` before place `i`, or at the end. -/
def putIn (i : Nat) (v : Val X) (vs : List (Val X)) : List (Val X) := vs.insertIdx (min i vs.length) v
def addPrompts : List (Val X) := m.prompts.map (fun w => placedAt 0 "Item::Prompt" (.load w)) ++ vs
def addWho : List (Val X) := match m.whoToFollow with | [] => vs | w :: _ => putIn 5 (placedAt 6 "Item::WhoToFollow" (.load w)) vs
def addCarousel : List (Val X) := match m.carousel with
  | none => vs | some c => putIn (m.carouselPosition - 1) (placedAt (wrap m.carouselPosition 32 true) "Item::VideoCarousel" (.load c)) vs
def addPush : List (Val X) := match m.push with | none => vs | some h => placedAt 0 "Item::PushToHome" (.load h) false :: vs
def addFrames : List (Val X) := if m.frames = [] then vs else withPlan (m.plan vs.length) vs
def addSurvey : List (Val X) := match m.survey with | none => vs | some s => putIn 11 (placedAt 12 "Item::FeedSurvey" (.load s)) vs
/-- All of them, in the order of the text. -/
def addAll : List (Val X) := addSurvey m (addFrames m (addPush m (addCarousel m (addWho m (addPrompts m vs)))))
end

/-- The variables of `select` hold these modules. -/
structure Has (R : Reads X) (m : Modules X) (rest : List (String × Val X)) : Prop where
  prompts : ∃ k, find "prompts" rest = some (k, .list (m.prompts.map .load))
  who : ∃ k, find "wtf_modules" rest = some (k, .list (m.whoToFollow.map .load))
  carousel : ∃ k, find "video_carousel" rest = some (k, opt (m.carousel.map .load))
  push : ∃ k, find "push_to_home" rest = some (k, opt (m.push.map .load))
  frames : ∃ k, find "frames" rest = some (k, .list (m.frames.map .frame))
  survey : ∃ k, find "feed_survey" rest = some (k, opt (m.survey.map .load))
  query : ∃ k q fs, find "query" rest = some (k, .query q) ∧ (R.field (.query q) "params").borrow = .struct "Params" fs ∧
    (R.method "get" (.struct "Params" fs) [.tag "VideoCarouselPosition"]).borrow = nat m.carouselPosition
  small : m.carouselPosition < 2 ^ 64
  /-- `frames::plan` gives slots and frames, and the numbers are far from 2^64. -/
  plan : ∀ len, (R.function "frames::plan" [.list (m.frames.map .frame), nat len]).borrow = planV (m.plan len)
  fits : ∀ len, (m.plan len).length < 2 ^ 63 ∧ ∀ p ∈ m.plan len, p.1 < 2 ^ 63
  /-- No variable has the name of a function that is called. -/
  fresh : ∀ f ∈ ["insert_prompts", "insert_who_to_follow", "insert_video_carousel", "pin_push_to_home", "insert_frames", "insert_feed_survey"], find f rest = none

/-! ## Order and position -/

/-- The post of a feed item. -/
def postV : Val X → Option Entry.Post
  | .struct _ [_, (_, .some (.con _ [.post p]))] => some p
  | _ => none

theorem putIn_posts (i : Nat) (v : Val X) (vs) (h : postV v = none) : (putIn i v vs).filterMap postV = vs.filterMap postV := by
  unfold putIn
  generalize min i vs.length = k
  induction vs generalizing k with
  | nil => cases k <;> simp [h]
  | cons u vs ih => cases k with
    | zero => simp [h]
    | succ k => simp only [List.insertIdx_succ_cons, List.filterMap_cons, ih]
theorem putIn_sub (i : Nat) (v : Val X) (vs) : List.Sublist vs (putIn i v vs) := by
  unfold putIn
  generalize min i vs.length = k
  induction vs generalizing k with
  | nil => simp
  | cons u vs ih => cases k with
    | zero => simp
    | succ k => simpa using ih k

theorem planStep_eq (acc : List (Val X) × Nat) (x) : ∃ i v, postV v = none ∧ (planStep acc x).1 = putIn i v acc.1 := by
  refine ⟨max (x.1.1 + x.2) acc.2, _, ?_, rfl⟩; rfl

theorem withPlan_same (plan) (vs : List (Val X)) : (withPlan plan vs).filterMap postV = vs.filterMap postV ∧ List.Sublist vs (withPlan plan vs) := by
  unfold withPlan
  suffices ∀ (l : List ((Nat × Entry.Frame) × Nat)) (acc : List (Val X) × Nat), (l.foldl planStep acc).1.filterMap postV = acc.1.filterMap postV ∧ List.Sublist acc.1 (l.foldl planStep acc).1 from this _ _
  intro l; induction l with
  | nil => intro acc; exact ⟨rfl, .refl _⟩
  | cons x l ih =>
    intro acc
    obtain ⟨i, v, hv, e⟩ := planStep_eq acc x
    have := ih (planStep acc x)
    rw [e, putIn_posts _ _ _ hv] at this
    exact ⟨this.1, (putIn_sub i v _).trans this.2⟩

/-- **The insertions move no post**: the posts are the same, in the same order. And every item that was there is still there with the position
that it had, also when other items now stand in front of it. -/
theorem addAll_same (m : Modules X) (vs : List (Val X)) : (addAll m vs).filterMap postV = vs.filterMap postV ∧ List.Sublist vs (addAll m vs) := by
  have join : ∀ {a b c : List (Val X)}, (b.filterMap postV = a.filterMap postV ∧ List.Sublist a b) → (c.filterMap postV = b.filterMap postV ∧ List.Sublist b c) →
      (c.filterMap postV = a.filterMap postV ∧ List.Sublist a c) := fun h g => ⟨g.1.trans h.1, h.2.trans g.2⟩
  have put : ∀ i (v : Val X) vs, postV v = none → ((putIn i v vs).filterMap postV = vs.filterMap postV ∧ List.Sublist vs (putIn i v vs)) :=
    fun i v vs h => ⟨putIn_posts i v vs h, putIn_sub i v vs⟩
  have none : ∀ vs : List (Val X), vs.filterMap postV = vs.filterMap postV ∧ List.Sublist vs vs := fun _ => ⟨rfl, .refl _⟩
  have h1 : (addPrompts m vs).filterMap postV = vs.filterMap postV ∧ List.Sublist vs (addPrompts m vs) := by
    unfold addPrompts
    refine ⟨?_, List.sublist_append_right ..⟩
    rw [List.filterMap_append, List.filterMap_map]
    rw [show (m.prompts.filterMap (postV ∘ fun w => placedAt 0 "Item::Prompt" (.load w))) = [] by simp [postV]]
    rfl
  have h2 : ∀ vs, (addWho m vs).filterMap postV = vs.filterMap postV ∧ List.Sublist vs (addWho m vs) := by
    intro vs; unfold addWho; split
    · exact none _
    · exact put _ _ _ rfl
  have h3 : ∀ vs, (addCarousel m vs).filterMap postV = vs.filterMap postV ∧ List.Sublist vs (addCarousel m vs) := by
    intro vs; unfold addCarousel; split
    · exact none _
    · exact put _ _ _ rfl
  have h4 : ∀ vs, (addPush m vs).filterMap postV = vs.filterMap postV ∧ List.Sublist vs (addPush m vs) := by
    intro vs; unfold addPush; split
    · exact none _
    · exact ⟨rfl, .cons _ (.refl _)⟩
  have h5 : ∀ vs, (addFrames m vs).filterMap postV = vs.filterMap postV ∧ List.Sublist vs (addFrames m vs) := by
    intro vs; unfold addFrames; split
    · exact none _
    · exact withPlan_same _ _
  have h6 : ∀ vs, (addSurvey m vs).filterMap postV = vs.filterMap postV ∧ List.Sublist vs (addSurvey m vs) := by
    intro vs; unfold addSurvey; split
    · exact none _
    · exact put _ _ _ rfl
  exact join (join (join (join (join h1 (h2 _)) (h3 _)) (h4 _)) (h5 _)) (h6 _)

/-! ## The text does this -/

section
variable {R : Reads X} {m : Modules X} {rest : List (String × Val X)} (H : Has R m rest) (vs : List (Val X)) (type : String) (below : St X) (n : Nat)

theorem call_two {ev : Rs → M X (Val X)} {g x : String} {k : Nat} {v : Val X} {t : St X} (hg : find g rest = none) (hx : find x rest = some (k, v)) (free : v.owns = false) (look : v.borrow = v)
    (n1 : (g = "blended") = False) (n2 : (x = "blended") = False) (n3 : (g = "while") = False) (n4 : (g = "..=") = False)
    (hc : callFn published R (step published R ev) g [blended rest below, v] (holding rest type below vs) = .ok .unit t) :
    step published R (step published R (step published R ev)) (.semi (.call (.var g) (.cons (.addrMut (.var "blended")) (.cons (.var x) .nil)))) (holding rest type below vs) = .ok .unit t := by
  simp only [↓run_semi, ↓run_bind, run_function published R (step published R ev) _ g _ n3 n4, ↓run_variable, find, n1, reduceIte, hg, Option.map, ↓run_args, ↓run_args0,
    ↓run_addrMut, ↓run_pointer, isPlace, ↓run_place_var, ↓run_pure, ↓run_var, n2, hx, free, look, Val.borrow]
  simp only [hc]

/-- The same with one more argument, `p`, that has a value and changes nothing. -/
theorem call_three {ev : Rs → M X (Val X)} {g x : String} {k : Nat} {v w : Val X} {p : Rs} {t : St X} (hg : find g rest = none) (hx : find x rest = some (k, v)) (free : v.owns = false) (look : v.borrow = v)
    (n1 : (g = "blended") = False) (n2 : (x = "blended") = False) (n3 : (g = "while") = False) (n4 : (g = "..=") = False)
    (hp : step published R ev p (holding rest type below vs) = .ok w (holding rest type below vs))
    (hc : callFn published R (step published R ev) g [blended rest below, v, w] (holding rest type below vs) = .ok .unit t) :
    step published R (step published R (step published R ev)) (.semi (.call (.var g) (.cons (.addrMut (.var "blended")) (.cons (.var x) (.cons p .nil))))) (holding rest type below vs) = .ok .unit t := by
  simp only [↓hp, ↓run_semi, ↓run_bind, run_function published R (step published R ev) _ g _ n3 n4, ↓run_variable, find, n1, reduceIte, hg, Option.map, ↓run_args, ↓run_args0,
    ↓run_addrMut, ↓run_pointer, isPlace, ↓run_place_var, ↓run_pure, ↓run_var, n2, hx, free, look, Val.borrow]
  simp only [hc]

mutual
theorem borrow_borrow (v : Val X) : v.borrow.borrow = v.borrow := by
  cases v with
  | some v => simpa [Val.borrow] using borrow_borrow v
  | list vs => simpa [Val.borrow] using borrows_borrows vs
  | tup vs => simpa [Val.borrow] using borrows_borrows vs
  | con n vs => simpa [Val.borrow] using borrows_borrows vs
  | struct n fs => simpa [Val.borrow] using borrowFields_borrow fs
  | _ => simp [Val.borrow]
theorem borrows_borrows (vs : List (Val X)) : borrows (borrows vs) = borrows vs := by
  cases vs with
  | nil => simp [borrows]
  | cons v vs => simp [borrows, borrow_borrow v, borrows_borrows vs]
theorem borrowFields_borrow (fs : List (String × Val X)) : borrowFields (borrowFields fs) = borrowFields fs := by
  cases fs with
  | nil => simp [borrowFields]
  | cons p fs => obtain ⟨f, v⟩ := p; simp [borrowFields, borrow_borrow v, borrowFields_borrow fs]
end

/-- `query.params.get(VideoCarouselPosition) as usize` -/
abbrev positionText : Rs := .cast (.mcall (.field (.var "query") "params") "get" .nil (.cons (.path "VideoCarouselPosition") .nil)) (.ty "usize" .nil)

theorem no_get (t : String) : published.method t "get" = none := by
  show methods t "get" = none
  unfold methods
  dsimp only
  repeat' split
  all_goals first | rfl | simp_all

theorem position_read {ev : Rs → M X (Val X)} {q : Query X} {fs : List (String × Val X)} {k p : Nat} (hq : find "query" rest = some (k, .query q))
    (h1 : (R.field (.query q) "params").borrow = .struct "Params" fs)
    (h2 : (R.method "get" (.struct "Params" fs) [.tag "VideoCarouselPosition"]).borrow = nat p) (h3 : p < 2 ^ 64) :
    step published R (step published R (step published R ev)) positionText (holding rest type below vs) = .ok (nat p) (holding rest type below vs) := by
  have at_params : ∀ ev : Rs → M X (Val X), look R ev (.field (.var "query") "params") (holding rest type below vs) = .ok (.struct "Params" fs) (holding rest type below vs) := by
    intro ev
    show (do let v ← look R ev (.var "query"); let w ← lift (field R "params" v); pure w.borrow : M X (Val X)) _ = _
    simp only [↓run_bind, ↓run_look_var, ↓run_variable, find, String.reduceEq, reduceIte, hq, Option.map, Val.owns, Val.holds, Val.borrow, ↓run_pure, field, h1, ↓run_lift]
    rw [show borrowFields fs = fs by have := congrArg Val.borrow h1; rw [borrow_borrow, h1] at this; simpa [Val.borrow] using this.symm]
  have get : callMethod published R (step published R ev) (.field (.var "query") "params") "get" (.cons (.path "VideoCarouselPosition") .nil) (holding rest type below vs)
      = .ok (nat p) (holding rest type below vs) := by
    unfold callMethod
    simp only [isWrite, writesWith, no_get, isPlace, argCount, String.reduceEq, false_and, or_false, true_or, decide_false, Bool.false_eq_true, reduceIte, ↓run_bind, at_params]
    rw [run_callOn _ _ _ _ _ _ _ (by decide)]
    simp only [show looks "get" = true by decide, reduceIte, ↓run_bind, at_params, ↓run_args, ↓run_args0, ↓run_path, ↓run_pure, no_get, ↓run_lift, String.reduceEq, show published.constant "VideoCarouselPosition" = none from rfl,
      named, method, show telemetryMethod "get" = false by decide, show outsideMethod "get" = true by decide, h2, Bool.false_eq_true]
  have w : wrap p 64 false = p := by unfold wrap; simp; omega
  simp only [↓run_cast, ↓run_method, get, ↓run_bind, castTo, w, ↓run_lift, String.reduceEq, reduceIte, true_or]

variable {vs type below n}
theorem length_putIn (i : Nat) (v : Val X) (vs) : (putIn i v vs).length = vs.length + 1 := by
  unfold putIn; rw [List.length_insertIdx]; simp; omega

theorem free_loads' (ws : List X) : (Val.list (ws.map .load)).owns = false := by
  simp only [Val.owns, Val.holds]; exact free_loads ..
theorem look_loads (ws : List X) : (Val.list (ws.map .load)).borrow = .list (ws.map .load) := by
  simp only [Val.borrow]; rw [borrow_loads]

theorem adds_prompts (H : Has R m rest) : eval published R (n+32) (.semi (.call (.var "insert_prompts") (.cons (.addrMut (.var "blended")) (.cons (.var "prompts") .nil)))) (holding rest type below vs)
    = .ok .unit (holding rest type below (addPrompts m vs)) := by
  obtain ⟨k, hx⟩ := H.prompts
  exact call_two vs type below (H.fresh _ (by simp)) hx (free_loads' _) (look_loads _) (by simp) (by simp) (by simp) (by simp) (places_prompts R vs rest type below (n+10) m.prompts)

theorem adds_who (H : Has R m rest) : eval published R (n+32) (.semi (.call (.var "insert_who_to_follow") (.cons (.addrMut (.var "blended")) (.cons (.var "wtf_modules") .nil)))) (holding rest type below vs)
    = .ok .unit (holding rest type below (addWho m vs)) := by
  obtain ⟨k, hx⟩ := H.who
  refine call_two vs type below (H.fresh _ (by simp)) hx (free_loads' _) (look_loads _) (by simp) (by simp) (by simp) (by simp) ?_
  unfold addWho
  cases m.whoToFollow with
  | nil => exact places_no_who R vs rest type below (n+10)
  | cons w ws => exact places_who R vs rest type below (n+10) w ws

theorem adds_survey (H : Has R m rest) : eval published R (n+32) (.semi (.call (.var "insert_feed_survey") (.cons (.addrMut (.var "blended")) (.cons (.var "feed_survey") .nil)))) (holding rest type below vs)
    = .ok .unit (holding rest type below (addSurvey m vs)) := by
  obtain ⟨k, hx⟩ := H.survey
  unfold addSurvey
  cases h : m.survey with
  | none => rw [h] at hx; exact call_two vs type below (H.fresh _ (by simp)) hx rfl rfl (by simp) (by simp) (by simp) (by simp) (places_no_survey R vs rest type below (n+10))
  | some w => rw [h] at hx; exact call_two vs type below (H.fresh _ (by simp)) hx rfl rfl (by simp) (by simp) (by simp) (by simp) (places_survey R vs rest type below (n+10) w)

theorem adds_push (H : Has R m rest) : eval published R (n+32) (.semi (.call (.var "pin_push_to_home") (.cons (.addrMut (.var "blended")) (.cons (.var "push_to_home") .nil)))) (holding rest type below vs)
    = .ok .unit (holding rest type below (addPush m vs)) := by
  obtain ⟨k, hx⟩ := H.push
  unfold addPush
  cases h : m.push with
  | none => rw [h] at hx; exact call_two vs type below (H.fresh _ (by simp)) hx rfl rfl (by simp) (by simp) (by simp) (by simp) (places_no_push R vs rest type below (n+10))
  | some w => rw [h] at hx; exact call_two vs type below (H.fresh _ (by simp)) hx rfl rfl (by simp) (by simp) (by simp) (by simp) (places_push R vs rest type below (n+10) w)

theorem adds_carousel (H : Has R m rest) : eval published R (n+32) (.semi (.call (.var "insert_video_carousel") (.cons (.addrMut (.var "blended")) (.cons (.var "video_carousel") (.cons positionText .nil))))) (holding rest type below vs)
    = .ok .unit (holding rest type below (addCarousel m vs)) := by
  obtain ⟨k, hx⟩ := H.carousel
  obtain ⟨k', q, fs, hq, h1, h2⟩ := H.query
  have hp := position_read vs type below (ev := eval published R (n+27)) hq h1 h2 H.small
  unfold addCarousel
  cases h : m.carousel with
  | none => rw [h] at hx; exact call_three vs type below (H.fresh _ (by simp)) hx rfl rfl (by simp) (by simp) (by simp) (by simp) hp (places_no_carousel R vs rest type below (n+10) _)
  | some w => rw [h] at hx; exact call_three vs type below (H.fresh _ (by simp)) hx rfl rfl (by simp) (by simp) (by simp) (by simp) hp (places_carousel R vs rest type below (n+10) w _)

theorem adds_frames (H : Has R m rest) (hv : vs.length < 2 ^ 63) : eval published R (n+32) (.semi (.call (.var "insert_frames") (.cons (.addrMut (.var "blended")) (.cons (.var "frames") .nil)))) (holding rest type below vs)
    = .ok .unit (holding rest type below (addFrames m vs)) := by
  obtain ⟨k, hx⟩ := H.frames
  have free : ∀ fs : List Entry.Frame, (Val.list (fs.map .frame) : Val X).owns = false := by
    intro fs; simp only [Val.owns, Val.holds]; induction fs <;> simp_all [anyHolds, Val.holds]
  have look : ∀ fs : List Entry.Frame, (Val.list (fs.map .frame) : Val X).borrow = .list (fs.map .frame) := by
    intro fs; simp only [Val.borrow, Val.list.injEq]; induction fs <;> simp_all [borrows, Val.borrow]
  refine call_two vs type below (H.fresh _ (by simp)) hx (free _) (look _) (by simp) (by simp) (by simp) (by simp) ?_
  have hp := H.plan vs.length
  have hf := H.fits vs.length
  unfold addFrames
  cases h : m.frames with
  | nil => exact places_no_frames R vs rest type below (n+10)
  | cons f fs =>
    rw [h] at hp
    simp only [reduceCtorEq, reduceIte]
    exact places_frames R vs rest type below n f fs _ hp (by omega) fun p h => by have := hf.2 p h; omega

/-- **The six insertions of `BlenderSelector::select`**, run from their text on any blended feed, leave the feed `addAll m vs`, and touch no other variable. -/
theorem run_insertions (H : Has R m rest) (hv : vs.length + m.prompts.length + 3 < 2 ^ 63) :
    seq (eval published R (n+32)) insertions (holding rest type below vs) = .ok .unit (holding rest type below (addAll m vs)) := by
  have l1 : (addPrompts m vs).length = m.prompts.length + vs.length := by simp [addPrompts]
  have l2 : ∀ vs, (addWho m vs).length ≤ vs.length + 1 := by intro vs; unfold addWho; split <;> simp [length_putIn]
  have l3 : ∀ vs, (addCarousel m vs).length ≤ vs.length + 1 := by intro vs; unfold addCarousel; split <;> simp [length_putIn]
  have l4 : ∀ vs, (addPush m vs).length ≤ vs.length + 1 := by intro vs; unfold addPush; split <;> simp
  have h4 := l4 (addCarousel m (addWho m (addPrompts m vs)))
  have h3 := l3 (addWho m (addPrompts m vs))
  have h2 := l2 (addPrompts m vs)
  rw [insertions_are]
  simp only [run_seq, run_seq1, run_bind, adds_prompts H, adds_who H, adds_carousel H, adds_push H]
  rw [adds_frames H (by omega)]
  simp only [adds_survey H]
  rfl
end
end BlenderProof
