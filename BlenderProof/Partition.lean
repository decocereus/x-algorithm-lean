import BlenderProof.Insertions

/-!
**How `partition_feed_items` splits what reached the selector**, from its text and for every list of items.
-/
namespace BlenderProof
open Bridge (Rs)
open ServerProof (FeedItem Item Query)
open ForYou

variable {X : Type} (R : Reads X)

/-- What the text has put aside so far. -/
structure Parts (X : Type) where
  posts : List Entry.Post := []
  ads : List X := []
  whoToFollow : List X := []
  prompts : List X := []
  push : Option X := none
  frames : List Entry.Frame := []
  survey : Option X := none
  carousel : Option X := none

/-- The kinds of items that the text knows, other than posts and frames. -/
def known : List String := ["Item::Ad", "Item::WhoToFollow", "Item::Prompt", "Item::PushToHome", "Item::FeedSurvey", "Item::VideoCarousel"]

/-- One item more. Of the kinds with one place, a later item takes the place of an earlier one. -/
def Parts.add (c : Parts X) (i : FeedItem X) : Parts X := match i.item with
  | .post p => { c with posts := c.posts ++ [p] }
  | .frame f => { c with frames := c.frames ++ [f] }
  | .unset => c
  | .other x =>
    if R.kind x = "Item::Ad" then { c with ads := c.ads ++ [x] }
    else if R.kind x = "Item::WhoToFollow" then { c with whoToFollow := c.whoToFollow ++ [x] }
    else if R.kind x = "Item::Prompt" then { c with prompts := c.prompts ++ [x] }
    else if R.kind x = "Item::PushToHome" then { c with push := some x }
    else if R.kind x = "Item::FeedSurvey" then { c with survey := some x }
    else if R.kind x = "Item::VideoCarousel" then { c with carousel := some x }
    else c
def partsOf (cs : List (FeedItem X)) : Parts X := cs.foldl (Parts.add R) {}

/-- The variables of the text. -/
abbrev Parts.env (c : Parts X) : List (String × Val X) := [("video_carousel", opt (c.carousel.map .load)), ("feed_survey", opt (c.survey.map .load)), ("frames", .list (c.frames.map .frame)),
  ("push_to_home", opt (c.push.map .load)), ("prompts", .list (c.prompts.map .load)), ("wtf_modules", .list (c.whoToFollow.map .load)), ("ads", .list (c.ads.map .load)), ("posts", .list (c.posts.map .post))]
/-- `PartitionedFeedItems` -/
abbrev Parts.val (c : Parts X) : Val X := .struct "PartitionedFeedItems" [("posts", .list (c.posts.map .post)), ("ads", .list (c.ads.map .load)), ("wtf_modules", .list (c.whoToFollow.map .load)),
  ("prompts", .list (c.prompts.map .load)), ("push_to_home", opt (c.push.map .load)), ("frames", .list (c.frames.map .frame)), ("feed_survey", opt (c.survey.map .load)), ("video_carousel", opt (c.carousel.map .load))]

theorem at_partition : published.function "selector" "partition_feed_items" = some ("selector", Src.partitionFeedItems) := rfl

theorem free_frames (fs : List Entry.Frame) : anyHolds true false (fs.map (Val.frame : _ → Val X)) = false := by induction fs <;> simp_all [anyHolds, Val.holds]
theorem borrow_frames (fs : List Entry.Frame) : borrows (fs.map (Val.frame : _ → Val X)) = fs.map .frame := by induction fs <;> simp_all [borrows, Val.borrow]
theorem owns_opt (x : Option X) : (opt (x.map .load) : Val X).holds true false = false := by cases x <;> rfl
theorem borrow_opt (x : Option X) : (opt (x.map .load) : Val X).borrow = opt (x.map .load) := by cases x <;> rfl



/-- An arm without a guard. -/
theorem run_arm (ev : Rs → M X (Val X)) (p b r : Rs) (v : Val X) (s : St X) : arms ev (.cons (.arm p .nil b) r) v s = match bindPat p v.borrow with
    | .error w => .no w
    | .ok .none => arms ev r v s
    | .ok (.some _) => match bindPat p v with
      | .ok (.some e) => inBlock (do push e; ev b) s
      | .ok .none => .no .stuck
      | .error w => .no w := by
  show (do match ← lift (bindPat p v.borrow) with
    | .none => arms ev r v
    | .some e => do
      let yes ← if Rs.nil = Rs.nil then pure true else inBlock do push e; truth (← ev .nil)
      if yes then match ← lift (bindPat p v) with | .some e => inBlock do push e; ev b | .none => stuck
      else arms ev r v : M X (Val X)) s = _
  rw [run_bind, run_lift]
  cases bindPat p v.borrow with
  | error w => rfl
  | ok o => cases o with
    | none => rfl
    | some e =>
      dsimp only
      rw [ite_eq_left rfl, run_bind, run_pure]
      dsimp only
      rw [ite_eq_left rfl, run_bind, run_lift]
      cases bindPat p v with
      | error w => rfl
      | ok o => cases o <;> rfl
theorem through_struct (g m : String) (fs : List (String × Val X)) (s : St X) : through R g (.struct m fs) s = match fieldOf g fs with | .some v => .ok v s | .none => .no .stuck := by
  show lift (field R g (.struct m fs)) s = _
  rw [run_lift]; unfold field; cases fieldOf g fs <;> rfl

mutual
/-- A look at a value without posts is the value. -/
theorem look_free (v : Val X) (h : v.holds true false = false) : v.borrow = v := by
  cases v with
  | post p => simp [Val.holds] at h
  | some v => simp only [Val.holds] at h; simp only [Val.borrow, look_free v h]
  | list vs => simp only [Val.holds] at h; simp only [Val.borrow, looks_free vs h]
  | tup vs => simp only [Val.holds] at h; simp only [Val.borrow, looks_free vs h]
  | con n vs => simp only [Val.holds] at h; simp only [Val.borrow, looks_free vs h]
  | struct n fs => simp only [Val.holds] at h; simp only [Val.borrow, lookFields_free fs h]
  | _ => rfl
theorem looks_free (vs : List (Val X)) (h : anyHolds true false vs = false) : borrows vs = vs := by
  cases vs with
  | nil => rfl
  | cons v vs => simp only [anyHolds, Bool.or_eq_false_iff] at h; simp only [borrows, look_free v h.1, looks_free vs h.2]
theorem lookFields_free (fs : List (String × Val X)) (h : anyField true false fs = false) : borrowFields fs = fs := by
  cases fs with
  | nil => rfl
  | cons p fs => obtain ⟨f, v⟩ := p; simp only [anyField, Bool.or_eq_false_iff] at h; simp only [borrowFields, look_free v h.1, lookFields_free fs h.2]
end

/-- What stays in a variable that is read: nothing, if it owned a post. -/
def leave (v : Val X) : Val X := if v.owns then .moved else v
def vacate (x : String) : List (String × Val X) → List (String × Val X)
  | [] => []
  | (y, v) :: r => if x = y then (y, leave v) :: r else (y, v) :: vacate x r
theorem find_slot {x : String} {env : List (String × Val X)} {k : Nat} {v : Val X} (h : find x env = some (k, v)) : k < env.length := by
  induction env with
  | nil => simp [find] at h
  | cons p env ih =>
    obtain ⟨y, w⟩ := p; simp only [find] at h; simp only [List.length_cons]; split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
    · have := ih h; omega
theorem take_found {x : String} {env : List (String × Val X)} {k : Nat} {v : Val X} (h : find x env = some (k, v)) (o : v.owns = true) :
    inEnv k (fun v => .ok (v, .moved)) env = .ok (v, vacate x env) := by
  induction env with
  | nil => simp [find] at h
  | cons p env ih =>
    obtain ⟨y, w⟩ := p; simp only [find] at h; simp only [inEnv, vacate]; split at h
    · next e => simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp [e, leave, o, Except.map]
    · next e => have := find_slot h; rw [ite_eq_right (by omega), ih h, ite_eq_right e]; rfl
theorem vacate_free {x : String} {env : List (String × Val X)} {k : Nat} {v : Val X} (h : find x env = some (k, v)) (o : v.owns = false) : vacate x env = env := by
  induction env with
  | nil => rfl
  | cons p env ih =>
    obtain ⟨y, w⟩ := p; simp only [find] at h; simp only [vacate]; split at h
    · next e => simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp [e, leave, o]
    · next e => rw [ite_eq_right e, ih h]

/-- **A variable that is read gives its value**, whether or not it owns a post. -/
theorem run_read_var (ev : Rs → M X (Val X)) (x : String) (f : Frame X) (s : St X) : step published R ev (.var x) (f :: s) = match find x f.env with
    | .some (_, v) => .ok v ({ f with env := vacate x f.env } :: s)
    | .none => .ok (.tag x) (f :: s) := by
  rw [run_var, run_bind, run_variable]
  cases h : find x f.env with
  | none => rfl
  | some p =>
    obtain ⟨k, v⟩ := p
    dsimp only [Option.map]
    cases o : v.owns with
    | true =>
      dsimp only
      rw [run_take]
      simp only [inStack, ite_true, walk]
      rw [take_found h o]; rfl
    | false =>
      dsimp only
      rw [run_pure, vacate_free h o, look_free v o]

theorem leave_loads (xs : List X) : leave (.list (xs.map .load) : Val X) = .list (xs.map .load) := by unfold leave Val.owns Val.holds; rw [free_loads]; rfl
theorem leave_frames (xs : List Entry.Frame) : leave (.list (xs.map .frame) : Val X) = .list (xs.map .frame) := by unfold leave Val.owns Val.holds; rw [free_frames]; rfl
theorem leave_opt (x : Option X) : leave (opt (x.map .load) : Val X) = opt (x.map .load) := by cases x <;> rfl
theorem leave_int (a : Int) (b) : leave (.int a b : Val X) = .int a b := rfl
theorem leave_bool (b) : leave (.bool b : Val X) = .bool b := rfl
theorem leave_str (b) : leave (.str b : Val X) = .str b := rfl
theorem leave_none : leave (.none : Val X) = .none := rfl
theorem leave_ref (r) : leave (.ref r : Val X) = .ref r := rfl

/-- `runs`, with `run_read_var` for a variable. -/
macro "goes" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [$ls,*, ↓run_call, ↓run_bind, ↓run_here, named, typeIn, ↓run_text, params,
  Option.map, ↓run_frame, ↓run_eval, ↓run_blk, ↓run_block, ↓run_seq0, ↓run_seq1, ↓run_seq, ↓run_let, ↓run_semi, ↓run_ret, ↓run_early, ↓run_tup, ↓run_truth, ↓run_if,
  ↓run_read_var, vacate, leave_loads, leave_frames, leave_opt, leave_int, leave_bool, leave_str, leave_none, leave_ref, ↓run_path, ↓run_int, ↓run_cast, ↓run_con, ↓run_struct, ↓run_args0, ↓run_args, ↓run_inits0, ↓run_inits, ↓run_variable, find, ↓run_pure, ↓run_lift, ↓run_take,
  ↓run_put, ↓run_lookAt, ↓run_push, ↓run_place_var, ↓run_pointer, ↓run_look_var, ↓run_write, ↓run_read, ↓run_callOn, ↓run_ite, ↓run_for, ↓run_function, ↓run_addrMut,
  ↓run_assign, ↓run_bin, ↓run_match, ↓run_bindTo,
  isWrite, writesWith, looks, takesFn, argCount, isPlace, typeOf, no_method, inStack, inEnv, walk, Except.map, bindPat, bindPats, isRest, trim, depth, Val.owns, Val.holds,
  anyHolds, Val.borrow, opt, method, listMethod, optMethod, intMethod, write, items, telemetryMethod, to_i32, insert_at, far2, far3, free_loads, borrow_loads, borrows_length, borrows,
  List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.cons_append, List.nil_append, List.append_nil, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil,
  List.isEmpty_nil, List.isEmpty_cons, List.drop_zero, List.drop_succ_cons, Nat.add_sub_cancel, Nat.sub_self, Nat.reduceAdd, Nat.reduceSub, Nat.reduceEqDiff, Nat.zero_add,
  Nat.add_eq_left, Nat.succ_ne_self, Nat.add_eq_zero_iff, Nat.left_eq_add, Nat.add_right_cancel_iff,
  Bridge.Rs.path.injEq, Bridge.Rs.var.injEq, Int.reduceSub, Int.reduceToNat, Int.cast_ofNat_Int, reduceIte, reduceCtorEq, String.reduceEq, or_true, true_or, or_false, false_or,
  or_self, and_true, true_and, false_and, and_false, decide_true, decide_false, Bool.false_eq_true, Bool.or_false, Bool.or_true, Bool.false_or])

/-- The body of the loop. -/
def roundText : Rs := match Src.partitionFeedItems with
  | .fn _ _ _ (.blk (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons (.forE _ _ b) _)))))))))) => b
  | _ => .nil

/-- The variables, with any values. -/
abbrev partEnv (vc fs pth : Val X) (frames prompts wtf ads posts : List (Val X)) (v : Val X) : List (String × Val X) :=
  [("video_carousel", vc), ("feed_survey", fs), ("frames", .list frames), ("push_to_home", pth), ("prompts", .list prompts), ("wtf_modules", .list wtf), ("ads", .list ads), ("posts", .list posts), ("items", v)]

/-- One round of the loop, for the item `w`. -/
abbrev oneRound (n : Nat) (w : Val X) (s : St X) : Out X Unit := inBlock (do bindTo (.var "item") w; let _ ← eval published R (n+12) roundText; pure ()) s
abbrev itemOf (position : Int) (w : Val X) : Val X := .struct "FeedItem" [("position", .int position true), ("item", w)]

macro "round" : tactic => `(tactic| (
  simp only [oneRound, itemOf, roundText, Src.partitionFeedItems]
  runs [↓run_field, ↓run_arm, ↓through_struct, fieldOf, anyField, borrowFields, partEnv, ite_true, ite_false]))


/-- **One round of the loop.** An item with a kind that the text does not know would stop the run. In Rust there is none. -/
theorem partition_round (c : Parts X) (i : FeedItem X) (hk : ∀ x, i.item = .other x → R.kind x ∈ known) (below : St X) (n : Nat) (v : Val X) :
    oneRound R n (itemV R i) (⟨c.env ++ [("items", v)], "", "selector"⟩ :: below) = .ok () (⟨(c.add R i).env ++ [("items", v)], "", "selector"⟩ :: below) := by
  have post : ∀ vc fs pth frames prompts wtf ads posts position (p : Entry.Post), oneRound R n (itemOf position (.some (.con "Item::Post" [.post p])))
      (⟨partEnv vc fs pth frames prompts wtf ads posts v, "", "selector"⟩ :: below) = .ok () (⟨partEnv vc fs pth frames prompts wtf ads (posts ++ [.post p]) v, "", "selector"⟩ :: below) := by
    intros; round
  have frame : ∀ vc fs pth frames prompts wtf ads posts position (p : Entry.Frame), oneRound R n (itemOf position (.some (.con "Item::Frame" [.frame p])))
      (⟨partEnv vc fs pth frames prompts wtf ads posts v, "", "selector"⟩ :: below) = .ok () (⟨partEnv vc fs pth (frames ++ [.frame p]) prompts wtf ads posts v, "", "selector"⟩ :: below) := by
    intros; round
  have unset : ∀ vc fs pth frames prompts wtf ads posts position, oneRound R n (itemOf position .none)
      (⟨partEnv vc fs pth frames prompts wtf ads posts v, "", "selector"⟩ :: below) = .ok () (⟨partEnv vc fs pth frames prompts wtf ads posts v, "", "selector"⟩ :: below) := by
    intros; round
  have ad : ∀ vc fs pth frames prompts wtf ads posts position (p : X), oneRound R n (itemOf position (.some (.con "Item::Ad" [.load p])))
      (⟨partEnv vc fs pth frames prompts wtf ads posts v, "", "selector"⟩ :: below) = .ok () (⟨partEnv vc fs pth frames prompts wtf (ads ++ [.load p]) posts v, "", "selector"⟩ :: below) := by
    intros; round
  have who : ∀ vc fs pth frames prompts wtf ads posts position (p : X), oneRound R n (itemOf position (.some (.con "Item::WhoToFollow" [.load p])))
      (⟨partEnv vc fs pth frames prompts wtf ads posts v, "", "selector"⟩ :: below) = .ok () (⟨partEnv vc fs pth frames prompts (wtf ++ [.load p]) ads posts v, "", "selector"⟩ :: below) := by
    intros; round
  have prompt : ∀ vc fs pth frames prompts wtf ads posts position (p : X), oneRound R n (itemOf position (.some (.con "Item::Prompt" [.load p])))
      (⟨partEnv vc fs pth frames prompts wtf ads posts v, "", "selector"⟩ :: below) = .ok () (⟨partEnv vc fs pth frames (prompts ++ [.load p]) wtf ads posts v, "", "selector"⟩ :: below) := by
    intros; round
  have push : ∀ vc fs (o : Option X) frames prompts wtf ads posts position (p : X), oneRound R n (itemOf position (.some (.con "Item::PushToHome" [.load p])))
      (⟨partEnv vc fs (opt (o.map .load)) frames prompts wtf ads posts v, "", "selector"⟩ :: below) = .ok () (⟨partEnv vc fs (.some (.load p)) frames prompts wtf ads posts v, "", "selector"⟩ :: below) := by
    intro _ _ o; cases o <;> intros <;> round
  have survey : ∀ vc (o : Option X) pth frames prompts wtf ads posts position (p : X), oneRound R n (itemOf position (.some (.con "Item::FeedSurvey" [.load p])))
      (⟨partEnv vc (opt (o.map .load)) pth frames prompts wtf ads posts v, "", "selector"⟩ :: below) = .ok () (⟨partEnv vc (.some (.load p)) pth frames prompts wtf ads posts v, "", "selector"⟩ :: below) := by
    intro _ o; cases o <;> intros <;> round
  have carousel : ∀ (o : Option X) fs pth frames prompts wtf ads posts position (p : X), oneRound R n (itemOf position (.some (.con "Item::VideoCarousel" [.load p])))
      (⟨partEnv (opt (o.map .load)) fs pth frames prompts wtf ads posts v, "", "selector"⟩ :: below) = .ok () (⟨partEnv (.some (.load p)) fs pth frames prompts wtf ads posts v, "", "selector"⟩ :: below) := by
    intro o; cases o <;> intros <;> round
  obtain ⟨position, item⟩ := i
  cases item with
  | post p => exact (post _ _ _ _ _ _ _ _ position p).trans (by simp [Parts.add, partEnv])
  | frame p => exact (frame _ _ _ _ _ _ _ _ position p).trans (by simp [Parts.add, partEnv])
  | unset => exact (unset _ _ _ _ _ _ _ _ position).trans (by simp [Parts.add, partEnv])
  | other x =>
    have hk := hk x rfl
    simp only [known, List.mem_cons, List.not_mem_nil, or_false] at hk
    simp only [itemV, Parts.add]
    rcases hk with h | h | h | h | h | h <;> rw [h]
    · exact (ad _ _ _ _ _ _ _ _ position x).trans (by simp [partEnv])
    · exact (who _ _ _ _ _ _ _ _ position x).trans (by simp [partEnv])
    · exact (prompt _ _ _ _ _ _ _ _ position x).trans (by simp [partEnv])
    · exact push _ _ c.push _ _ _ _ _ position x
    · exact survey _ c.survey _ _ _ _ _ _ position x
    · exact carousel c.carousel _ _ _ _ _ _ _ position x

/-- **The text of `partition_feed_items`** gives `partsOf`: the posts in the order they came in, and so on. -/
theorem partitions (cs : List (FeedItem X)) (hk : ∀ i ∈ cs, ∀ x, i.item = .other x → R.kind x ∈ known) (f : Frame X) (hf : f.file = "selector") (below : St X) (n : Nat) :
    callFn published R (eval published R (n+20)) "partition_feed_items" [.list (cs.map (itemV R))] (f :: below) = .ok (partsOf R cs).val (f :: below) := by
  obtain ⟨env, type, file⟩ := f
  dsimp only at hf; subst hf
  have go : ∀ v, loop (fun w => do bindTo (.var "item") w; let _ ← eval published R (n+6+12) roundText; pure ()) (cs.map (itemV R)) (⟨({} : Parts X).env ++ [("items", v)], "", "selector"⟩ :: ⟨env, type, "selector"⟩ :: below)
      = .ok .unit (⟨(partsOf R cs).env ++ [("items", v)], "", "selector"⟩ :: ⟨env, type, "selector"⟩ :: below) := by
    intro v
    refine loop_inv (fun i => ⟨((cs.take i).foldl (Parts.add R) {}).env ++ [("items", v)], "", "selector"⟩ :: ⟨env, type, "selector"⟩ :: below) (by simp) ?_ (by simp [partsOf])
    intro i a ha
    rw [List.getElem?_map] at ha
    cases hc : cs[i]? with
    | none => simp [hc] at ha
    | some c =>
      rw [hc] at ha; injection ha with ha; subst ha
      rw [List.take_add_one, hc]
      simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact partition_round R _ c (hk c (List.mem_of_getElem? hc)) _ (n+6) v
  goes [at_partition, Src.partitionFeedItems, libraryFunction, show published.function "selector" "Vec::new" = none from rfl]
  rw [show n + 18 = n + 6 + 12 from rfl]
  have go := go (leave (.list (cs.map (itemV R))))
  simp only [roundText, Src.partitionFeedItems, Parts.env, List.map_nil, Option.map, opt, List.cons_append, List.nil_append] at go
  rw [go]
  goes [Parts.val]
end BlenderProof
