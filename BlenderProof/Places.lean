import BlenderProof.Rules

/-!
**Where the other items go**, from the texts of the insertion functions and for every list of blended items. `below` and `rest` are whatever
else is on the stack, and `R` is any outside world.
-/
namespace BlenderProof
open Bridge (Rs)
open ForYou

variable {X : Type} (R : Reads X)

theorem at_who : published.function "selector" "insert_who_to_follow" = some ("selector", Src.insertWhoToFollow) := rfl
theorem at_prompts : published.function "selector" "insert_prompts" = some ("selector", Src.insertPrompts) := rfl
theorem at_carousel : published.function "selector" "insert_video_carousel" = some ("selector", Src.insertVideoCarousel) := rfl
theorem at_push : published.function "selector" "pin_push_to_home" = some ("selector", Src.pinPushToHome) := rfl
theorem at_survey : published.function "selector" "insert_feed_survey" = some ("selector", Src.insertFeedSurvey) := rfl
theorem at_frames : published.function "selector" "insert_frames" = some ("selector", Src.insertFrames) := rfl
theorem at_planned : published.function "selector" "insert_planned_frames" = some ("selector", Src.insertPlannedFrames) := rfl
theorem at_plan : published.function "selector" "frames::plan" = none := rfl
theorem who_position : published.constant "WHO_TO_FOLLOW_POSITION" = some Src.whoToFollowPosition := rfl
theorem survey_position : published.constant "FEED_SURVEY_POSITION" = some Src.feedSurveyPosition := rfl
theorem prompts_position : published.constant "PROMPTS_POSITION" = some Src.promptsPosition := rfl
theorem no_method (m : String) : published.method "" m = none := rfl

theorem insert_at {l : List (Val X)} {i : Int} {v : Val X} (h : i.toNat ≤ l.length) :
    (if i.toNat ≤ l.length then (.ok (.unit, .list (l.insertIdx i.toNat v)) : Res (Val X × Val X)) else .error .panic) = .ok (.unit, .list (l.insertIdx i.toNat v)) :=
  ite_eq_left h
theorem to_i32 (n : Int) (s : Bool) : castTo R "i32" (.int n s) = .ok (.int (wrap n 32 true) true) := rfl
theorem free_loads (xs : List X) : anyHolds true false (xs.map (Val.load : X → Val X)) = false := by induction xs <;> simp_all [anyHolds, Val.holds]
theorem borrow_loads (xs : List X) : borrows (xs.map (Val.load : X → Val X)) = xs.map .load := by induction xs <;> simp_all [borrows, Val.borrow]
theorem borrows_length (vs : List (Val X)) : (borrows vs).length = vs.length := by induction vs <;> simp_all [borrows]

theorem far2 (a : Nat) : (a + 1 + 1 = a) = False := by simp; omega
theorem far3 (a : Nat) : (a + 1 + 1 + 1 = a) = False := by simp; omega

/-- Run what is reached. -/
macro "runs" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [$ls,*, ↓run_call, ↓run_bind, ↓run_here, named, typeIn, ↓run_text, params,
  Option.map, ↓run_frame, ↓run_eval, ↓run_blk, ↓run_block, ↓run_seq0, ↓run_seq1, ↓run_seq, ↓run_let, ↓run_semi, ↓run_ret, ↓run_early, ↓run_tup, ↓run_truth, ↓run_if,
  ↓run_var, ↓run_path, ↓run_int, ↓run_cast, ↓run_con, ↓run_struct, ↓run_args0, ↓run_args, ↓run_inits0, ↓run_inits, ↓run_variable, find, ↓run_pure, ↓run_lift, ↓run_take,
  ↓run_put, ↓run_lookAt, ↓run_push, ↓run_place_var, ↓run_pointer, ↓run_look_var, ↓run_write, ↓run_read, ↓run_callOn, ↓run_ite, ↓run_for, ↓run_function, ↓run_addrMut,
  ↓run_assign, ↓run_bin, ↓run_match, ↓run_bindTo,
  isWrite, writesWith, looks, takesFn, argCount, isPlace, typeOf, no_method, inStack, inEnv, walk, Except.map, bindPat, bindPats, isRest, trim, depth, Val.owns, Val.holds,
  anyHolds, Val.borrow, opt, method, listMethod, optMethod, intMethod, write, items, telemetryMethod, to_i32, insert_at, far2, far3, free_loads, borrow_loads, borrows_length, borrows,
  List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.cons_append, List.nil_append, List.append_nil, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil,
  List.isEmpty_nil, List.isEmpty_cons, List.drop_zero, List.drop_succ_cons, Nat.add_sub_cancel, Nat.sub_self, Nat.reduceAdd, Nat.reduceSub, Nat.reduceEqDiff, Nat.zero_add,
  Nat.add_eq_left, Nat.succ_ne_self, Nat.add_eq_zero_iff, Nat.left_eq_add, Nat.add_right_cancel_iff,
  Bridge.Rs.path.injEq, Bridge.Rs.var.injEq, Int.reduceSub, Int.reduceToNat, Int.cast_ofNat_Int, reduceIte, reduceCtorEq, String.reduceEq, or_true, true_or, or_false, false_or,
  or_self, and_true, true_and, false_and, and_false, decide_true, decide_false, Bool.false_eq_true, Bool.or_false, Bool.or_true, Bool.false_or])

/-- A feed item with this position and this payload. A position that is written as a literal is not marked as signed. -/
abbrev placedAt (position : Int) (kind : String) (v : Val X) (signed := true) : Val X := .struct "FeedItem" [("position", .int position signed), ("item", .some (.con kind [v]))]

/-- A loop whose rounds lead from `I i` to `I (i+1)`. -/
theorem loop_inv {α : Type} {body : α → M X Unit} {l : List α} {s t : St X} (I : Nat → St X) (h0 : s = I 0)
    (h : ∀ i a, l[i]? = some a → inBlock (body a) (I i) = .ok () (I (i+1))) (hn : I l.length = t) : loop body l s = .ok .unit t := by
  subst h0 hn
  induction l generalizing I with
  | nil => rfl
  | cons a l ih =>
    have h1 := h 0 a rfl
    have h2 := ih (fun i => I (i+1)) fun i b hb => h (i+1) b (by simpa using hb)
    simp only [loop, h1, List.length_cons]
    exact h2

theorem insertIdx_end {α : Type} (a b : List α) (x : α) : (a ++ b).insertIdx a.length x = a ++ x :: b := by
  induction a with
  | nil => simp
  | cons y a ih => simp [ih]

section
variable (vs : List (Val X)) (rest : List (String × Val X)) (type : String) (below : St X) (n : Nat)

/-- The stack of the caller, with `vs` in its variable `blended`. -/
abbrev holding (vs : List (Val X)) : St X := ⟨("blended", .list vs) :: rest, type, "selector"⟩ :: below
/-- `&mut blended` -/
abbrev blended : Val X := .ref ⟨below.length, rest.length, []⟩

/-- **Who to Follow.** Only the first module is used. It goes to place 5, or to the end of a shorter feed, and says that its position is 6. -/
theorem places_who (w : X) (ws : List X) :
    callFn published R (eval published R (n+20)) "insert_who_to_follow" [blended rest below, .list ((w :: ws).map .load)] (holding rest type below vs)
      = .ok .unit (holding rest type below (vs.insertIdx (min 5 vs.length) (placedAt 6 "Item::WhoToFollow" (.load w)))) := by
  have h : min 5 vs.length ≤ vs.length := Nat.min_le_right ..
  runs [at_who, who_position, Src.insertWhoToFollow, Src.whoToFollowPosition]
  rw [show (min (max 5 0) (vs.length : Int)).toNat = min 5 vs.length by omega, show wrap 6 32 true = 6 by decide]
  runs [h]
theorem places_no_who :
    callFn published R (eval published R (n+20)) "insert_who_to_follow" [blended rest below, .list []] (holding rest type below vs)
      = .ok .unit (holding rest type below vs) := by
  runs [at_who, Src.insertWhoToFollow]

/-- **The survey** goes to place 11, or to the end of a shorter feed, and says 12. -/
theorem places_survey (w : X) :
    callFn published R (eval published R (n+20)) "insert_feed_survey" [blended rest below, .some (.load w)] (holding rest type below vs)
      = .ok .unit (holding rest type below (vs.insertIdx (min 11 vs.length) (placedAt 12 "Item::FeedSurvey" (.load w)))) := by
  have h : min 11 vs.length ≤ vs.length := Nat.min_le_right ..
  runs [at_survey, survey_position, Src.insertFeedSurvey, Src.feedSurveyPosition]
  rw [show (min (max 11 0) (vs.length : Int)).toNat = min 11 vs.length by omega, show wrap 12 32 true = 12 by decide]
  runs [h]
theorem places_no_survey :
    callFn published R (eval published R (n+20)) "insert_feed_survey" [blended rest below, .none] (holding rest type below vs)
      = .ok .unit (holding rest type below vs) := by
  runs [at_survey, Src.insertFeedSurvey]

/-- **The carousel** goes one before the position `p` of the switch, or to the end of a shorter feed. It says `p`, as an `i32`. -/
theorem places_carousel (w : X) (p : Nat) :
    callFn published R (eval published R (n+20)) "insert_video_carousel" [blended rest below, .some (.load w), nat p] (holding rest type below vs)
      = .ok .unit (holding rest type below (vs.insertIdx (min (p - 1) vs.length) (placedAt (wrap p 32 true) "Item::VideoCarousel" (.load w)))) := by
  have h : min (p - 1) vs.length ≤ vs.length := Nat.min_le_right ..
  runs [at_carousel, Src.insertVideoCarousel]
  rw [show (min (max ((p : Int) - 1) 0) (vs.length : Int)).toNat = min (p - 1) vs.length by omega]
  runs [h]
theorem places_no_carousel (p : Val X) :
    callFn published R (eval published R (n+20)) "insert_video_carousel" [blended rest below, .none, p] (holding rest type below vs)
      = .ok .unit (holding rest type below vs) := by
  runs [at_carousel, Src.insertVideoCarousel]

/-- **The pushed post** goes in front, with position 0. -/
theorem places_push (w : X) :
    callFn published R (eval published R (n+20)) "pin_push_to_home" [blended rest below, .some (.load w)] (holding rest type below vs)
      = .ok .unit (holding rest type below (placedAt 0 "Item::PushToHome" (.load w) false :: vs)) := by
  runs [at_push, Src.pinPushToHome, Nat.zero_le, List.insertIdx_zero]
theorem places_no_push :
    callFn published R (eval published R (n+20)) "pin_push_to_home" [blended rest below, .none] (holding rest type below vs)
      = .ok .unit (holding rest type below vs) := by
  runs [at_push, Src.pinPushToHome]

/-- **The prompts** go in front, in their order. Each says position 0. -/
theorem places_prompts (ps : List X) :
    callFn published R (eval published R (n+20)) "insert_prompts" [blended rest below, .list (ps.map .load)] (holding rest type below vs)
      = .ok .unit (holding rest type below (ps.map (fun w => placedAt 0 "Item::Prompt" (.load w)) ++ vs)) := by
  runs [at_prompts, prompts_position, Src.insertPrompts, Src.promptsPosition]
  rw [loop_inv (t := ⟨[("blended", blended rest below), ("prompts", .list (ps.map .load))], "", "selector"⟩ :: holding rest type below (ps.map (fun w => placedAt 0 "Item::Prompt" (.load w)) ++ vs))
    fun i => ⟨[("blended", blended rest below), ("prompts", .list (ps.map .load))], "", "selector"⟩ :: holding rest type below ((ps.take i).map (fun w => placedAt 0 "Item::Prompt" (.load w)) ++ vs)]
  · runs [Nat.zero_le]
  · simp
  · intro i a ha
    obtain ⟨w, hw, rfl⟩ : ∃ w, ps[i]? = some w ∧ a = .tup [nat i, .load w] := by
      rw [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_map] at ha
      cases h : ps[i]? with
      | none => simp [h] at ha
      | some w => exact ⟨w, rfl, by simpa [h] using ha.symm⟩
    have hi : ((ps.take i).map (fun w => placedAt 0 "Item::Prompt" (.load w)) : List (Val X)).length = i := by
      have := (List.getElem?_eq_some_iff.1 hw).1
      simp; omega
    have hl : i ≤ ((ps.take i).map (fun w => placedAt 0 "Item::Prompt" (.load w)) ++ vs : List (Val X)).length := by simp only [List.length_append, hi]; omega
    have hput := insertIdx_end ((ps.take i).map (fun w => placedAt 0 "Item::Prompt" (.load w))) vs (placedAt 0 "Item::Prompt" (.load w))
    rw [hi] at hput
    have hnext : (ps.take (i+1)).map (fun w => placedAt 0 "Item::Prompt" (.load w)) ++ vs =
        (ps.take i).map (fun w => placedAt 0 "Item::Prompt" (.load w)) ++ (placedAt 0 "Item::Prompt" (.load w) :: vs : List (Val X)) := by
      rw [List.take_add_one, hw]; simp
    rw [hnext, ← hput]
    runs [prompts_position, Src.promptsPosition, Int.toNat_natCast]
    rw [show wrap 0 32 true = 0 by decide, ite_eq_left hl]
    runs [Nat.zero_le]
  · simp

/-- The frames of a plan, one after the other: the list and the first place that is still free. -/
def planStep (acc : List (Val X) × Nat) (x : (Nat × Entry.Frame) × Nat) : List (Val X) × Nat :=
  let i := min (max (x.1.1 + x.2) acc.2) acc.1.length
  (acc.1.insertIdx i (placedAt (wrap i 32 true) "Item::Frame" (.frame x.1.2)), i + 1)
def withPlan (plan : List (Nat × Entry.Frame)) (vs : List (Val X)) : List (Val X) := (plan.zipIdx.foldl planStep (vs, 0)).1
abbrev planV (plan : List (Nat × Entry.Frame)) : Val X := .list (plan.map fun p => .tup [nat p.1, .frame p.2])

theorem planStep_length (acc : List (Val X) × Nat) (x) : (planStep acc x).1.length = acc.1.length + 1 := by
  simp only [planStep]; rw [List.length_insertIdx]; simp; omega

/-- **Planned frames.** Frame number `k` goes to its slot plus `k`, but behind the frame before it and not past the end. It says where it went. -/
theorem places_planned (plan : List (Nat × Entry.Frame)) (m : List (String × Val X)) (hv : vs.length + plan.length < 2 ^ 64) (hs : ∀ p ∈ plan, p.1 + plan.length < 2 ^ 64) :
    callFn published R (eval published R (n+20)) "insert_planned_frames" [blended rest below, planV plan] (⟨m, "", "selector"⟩ :: holding rest type below vs)
      = .ok .unit (⟨m, "", "selector"⟩ :: holding rest type below (withPlan plan vs)) := by
  have hb : borrows (plan.map fun p => .tup [nat p.1, .frame p.2] : List (Val X)) = plan.map fun p => .tup [nat p.1, .frame p.2] := by
    induction plan with
    | nil => rfl
    | cons p plan ih => simp only [List.map_cons, borrows, Val.borrow]; rw [ih (by simp at hv; omega) fun q hq => by have := hs q (by simp [hq]); simp at this; omega]
  have ho : anyHolds true false (plan.map fun p => .tup [nat p.1, .frame p.2] : List (Val X)) = false := by
    clear hv hs hb
    induction plan with
    | nil => rfl
    | cons p plan ih => simp only [List.map_cons, anyHolds, Val.holds, ih, Bool.or_self]
  let acc (i : Nat) := (plan.zipIdx.take i).foldl planStep (vs, 0)
  have hacc : ∀ i, i ≤ plan.length → (acc i).1.length = vs.length + i ∧ (acc i).2 ≤ vs.length + i := by
    intro i; induction i with
    | zero => intro _; simp [acc]
    | succ i ih =>
      intro hi
      have ih := ih (by omega)
      obtain ⟨x, hx⟩ : ∃ x, plan.zipIdx[i]? = some x := ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
      have : acc (i+1) = planStep (acc i) x := by simp only [acc]; rw [List.take_add_one, hx]; simp
      rw [this, planStep_length]
      refine ⟨by omega, ?_⟩
      simp only [planStep]; omega
  runs [at_planned, Src.insertPlannedFrames, hb, ho]
  rw [loop_inv (t := ⟨[("next_index", nat (acc plan.length).2), ("blended", blended rest below), ("planned", planV plan)], "", "selector"⟩ :: ⟨m, "", "selector"⟩ :: holding rest type below (withPlan plan vs))
    fun i => ⟨[("next_index", nat (acc i).2), ("blended", blended rest below), ("planned", planV plan)], "", "selector"⟩ :: ⟨m, "", "selector"⟩ :: holding rest type below (acc i).1]
  · runs [Nat.zero_le]
  · simp [acc]
  · intro i a ha
    obtain ⟨p, hp, rfl⟩ : ∃ p, plan[i]? = some p ∧ a = .tup [nat i, .tup [nat p.1, .frame p.2]] := by
      rw [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_map] at ha
      cases h : plan[i]? with
      | none => simp [h] at ha
      | some w => exact ⟨w, rfl, by simpa [h] using ha.symm⟩
    have hi := (List.getElem?_eq_some_iff.1 hp).1
    obtain ⟨h1, h2⟩ := hacc i (by omega)
    have hslot := hs p (List.mem_of_getElem? hp)
    have hnext : acc (i+1) = planStep (acc i) (p, i) := by
      simp only [acc]; rw [List.take_add_one, List.getElem?_zipIdx, hp]; simp
    rw [hnext]
    generalize acc i = c at *
    obtain ⟨l, k⟩ := c
    dsimp only at h1 h2
    have hs1 : small (p.1 + i : Int) false = (.ok (nat (p.1 + i)) : Res (Val X)) := by
      unfold small; rw [ite_eq_right (by decide), ite_eq_right (by omega)]; simp [nat]
    have hs2 : small ((min (max (p.1 + i) k) l.length : Nat) + 1 : Int) false = (.ok (nat (min (max (p.1 + i) k) l.length + 1)) : Res (Val X)) := by
      unfold small; rw [ite_eq_right (by decide), ite_eq_right (by omega)]; simp [nat]
    have hle : min (max (p.1 + i) k) l.length ≤ l.length := Nat.min_le_right ..
    have hm : min (max ((p.1 + i : Nat) : Int) k) l.length = ((min (max (p.1 + i) k) l.length : Nat) : Int) := by omega
    runs [binary, isOrder, hs1, Int.toNat_natCast]
    rw [hm, Int.toNat_natCast, ite_eq_left hle]
    runs [binary, isOrder, hs2, planStep, Int.cast_ofNat_Int]
  · simp [acc, withPlan, List.take_of_length_le]

/-- **Frames**, with whatever `frames::plan` answered. -/
theorem places_frames (f : Entry.Frame) (fs : List Entry.Frame) (plan : List (Nat × Entry.Frame))
    (hp : (R.function "frames::plan" [.list ((f :: fs).map .frame), nat vs.length]).borrow = planV plan)
    (hv : vs.length + plan.length < 2 ^ 64) (hs : ∀ p ∈ plan, p.1 + plan.length < 2 ^ 64) :
    callFn published R (eval published R (n+30)) "insert_frames" [blended rest below, .list ((f :: fs).map .frame)] (holding rest type below vs)
      = .ok .unit (holding rest type below (withPlan plan vs)) := by
  have free : ∀ fs : List Entry.Frame, anyHolds true false (fs.map (Val.frame : _ → Val X)) = false := by intro fs; induction fs <;> simp_all [anyHolds, Val.holds]
  have look : ∀ fs : List Entry.Frame, borrows (fs.map (Val.frame : _ → Val X)) = fs.map .frame := by intro fs; induction fs <;> simp_all [borrows, Val.borrow]
  have free' : anyHolds true false (plan.map fun p => .tup [nat p.1, .frame p.2] : List (Val X)) = false := by
    clear hp hv hs
    induction plan with
    | nil => rfl
    | cons p plan ih => simp only [List.map_cons, anyHolds, Val.holds, ih, Bool.or_self]
  have look' : borrows (plan.map fun p => .tup [nat p.1, .frame p.2] : List (Val X)) = plan.map fun p => .tup [nat p.1, .frame p.2] := by
    clear hp hv hs free'
    induction plan with
    | nil => rfl
    | cons p plan ih => simp only [List.map_cons, borrows, Val.borrow, ih]
  rw [List.map_cons] at hp
  have go : ∀ m, callFn published R (eval published R (n+27)) "insert_planned_frames" [blended rest below, planV plan] (⟨m, "", "selector"⟩ :: holding rest type below vs)
      = .ok .unit (⟨m, "", "selector"⟩ :: holding rest type below (withPlan plan vs)) := fun m => places_planned R vs rest type below (n+7) plan m hv hs
  simp only [↓run_call, named, typeIn, String.reduceEq, reduceIte, at_planned] at go
  runs [at_frames, at_planned, Src.insertFrames, free, look, at_plan, libraryFunction, telemetryFunction, outsideFunction, hp, free', look']
  rw [go]
  runs [Nat.zero_le]
theorem places_no_frames :
    callFn published R (eval published R (n+20)) "insert_frames" [blended rest below, .list []] (holding rest type below vs)
      = .ok .unit (holding rest type below vs) := by
  runs [at_frames, Src.insertFrames]
end
end BlenderProof
