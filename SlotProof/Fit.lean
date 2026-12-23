import SlotProof.Rules

/-!
**What a check of one post says.** `class`, `compatible` and `fit` of `NeighbourChecker`, from their texts, for any post and ad.
-/
namespace SlotProof
open Bridge (Rs)
open BlenderProof ForYou

variable {X : Type}

/-- **What is assumed of the outside when a page has ads**: each answer has the type that the Rust has. `place` is the wish of an ad, `insert_position`. Nothing is said about the
values, so any verdict, any risk level, any exclusion and any tokenizer will do. -/
structure Typed (R : Reads X) (place : X → Int) : Prop where
  verdict : ∀ p, ∃ t, (R.method "brand_safety_verdict" (.seen p) []).borrow = .tag t
  /-- An ad has no `ad_adjacency_control`, or one with a risk level and a list of handles. -/
  control : ∀ x, (R.field (.load x) "ad_adjacency_control").borrow = .none ∨ ∃ fs hs, (R.field (.load x) "ad_adjacency_control").borrow = .some (.struct "Control" fs) ∧
    fieldOf "handles" fs = .some (.list hs) ∧ ∃ t, (R.method "brand_safety_risk" (.struct "Control" fs) []).borrow = .tag t
  wish : ∀ x, (R.field (.load x) "insert_position").borrow = .int (place x) true
  /-- `AdRules::keywords`, and `KeywordIndex::first_match` for any tokens. -/
  keywords : ∀ x a b, let k := (R.method "keywords" (.struct "AdRules" [("ad", .load x), ("sensitive", .bool a), ("bsr_high", .bool b), ("keywords", .tag "telemetry")]) []).borrow
    k = .none ∨ ∃ fs, k = .some (.struct "KeywordIndex" fs) ∧ ∀ t, (R.method "first_match" (.struct "KeywordIndex" fs) [t]).borrow = .none ∨ ∃ w, (R.method "first_match" (.struct "KeywordIndex" fs) [t]).borrow = .some (.str w)

theorem Typed.free {R : Reads X} {place} (_ : Typed R place) {x : X} {fs} (h : (R.field (.load x) "ad_adjacency_control").borrow = .some (.struct "Control" fs)) : borrowFields fs = fs := by
  have := congrArg Val.borrow h; rw [borrow_borrow, h] at this; simpa [Val.borrow] using this.symm

variable (R : Reads X)

/-- The variant that `PostClass::of` gives. -/
def classOf (p : Entry.Post) : String := match (R.method "brand_safety_verdict" (.seen p) []).borrow with
  | .tag t => if t = "BrandSafetyVerdict::HighRisk" then "PostClass::High" else if t = "BrandSafetyVerdict::MediumRisk" then "PostClass::Medium" else if t = "BrandSafetyVerdict::LowRisk" then "PostClass::Low" else "PostClass::Safe"
  | _ => "PostClass::Safe"

theorem classOf_cases (p : Entry.Post) : classOf R p = "PostClass::High" ∨ classOf R p = "PostClass::Medium" ∨ classOf R p = "PostClass::Low" ∨ classOf R p = "PostClass::Safe" := by
  unfold classOf; repeat' split
  all_goals simp

/-- `NeighbourChecker`: a look at the posts, and the tokens of those whose text was asked for. -/
abbrev checkerV (ps : List Entry.Post) (ts : List (Val X)) : Val X := .struct "NeighbourChecker" [("posts", .list (ps.map .seen)), ("tokens", .list ts)]
/-- `AdRules::new` -/
abbrev ruleV (x : X) (a b : Bool) : Val X := .struct "AdRules" [("ad", .load x), ("sensitive", .bool a), ("bsr_high", .bool b), ("keywords", .tag "telemetry")]

theorem leave_rule (x : X) (a b : Bool) : leave (ruleV x a b) = ruleV x a b := rfl

/-- What the tokenizer gives for the text of a post. -/
def textOf (p : Entry.Post) : Val X := (R.function "tokenize_tweet_text" [.str p.tweetText]).borrow

/-- One place for each post, empty or with the tokens of **its own** text. -/
structure Tokens (ps : List Entry.Post) (ts : List (Val X)) : Prop where
  length : ts.length = ps.length
  each : ∀ (i : Nat) t, ts[i]? = some t → t = .none ∨ ∃ p, ps[i]? = some p ∧ t = .some (textOf R p)
  free : anyHolds true false ts = false

variable {R} in
theorem Tokens.look {ps : List Entry.Post} {ts : List (Val X)} (H : Tokens R ps ts) : borrows ts = ts := looks_free _ H.free

theorem call_fit (ev : Rs → M X (Val X)) (e as : Rs) (v : Val X) (s : St X) : callText ev e as v "neighbours" Src.fit s =
    (do let r ← place ev e; let vs ← args ev as; runText ev (typeOf v) "neighbours" Src.fit (.ref r :: vs) : M X (Val X)) s := by
  show ((do let r ← place ev e; pure (.ref r) : M X (Val X)) >>= fun s => (do let vs ← args ev as; runText ev (typeOf v) "neighbours" Src.fit (s :: vs) : M X (Val X))) s = _
  simp only [run_bind]; cases place ev e s <;> rfl

/-- `x as i64` of an id. -/
theorem cast_id (i : Nat) : ∃ w, castTo R "i64" (.int i false) = .ok (.int w true) := ⟨_, rfl⟩

variable {R} in
theorem Tokens.set {ps : List Entry.Post} {ts : List (Val X)} (H : Tokens R ps ts) {i : Nat} {p : Entry.Post} (hp : ps[i]? = some p) : Tokens R ps (ts.set i (.some (textOf R p))) where
  length := by simp [H.length]
  each k t m := by
    rw [List.getElem?_set] at m
    split at m
    · next e =>
      subst e
      split at m
      · injection m with m; exact .inr ⟨p, hp, m.symm⟩
      · cases m
    · exact H.each k t m
  free := free_each.2 fun t m => by
    rcases List.mem_or_eq_of_mem_set m with m | rfl
    · exact free_each.1 H.free t m
    · have := borrow_free (R.function "tokenize_tweet_text" [.str p.tweetText]); simpa [Val.holds, textOf] using this

section
variable {R} {place : X → Int} (W : Typed R place)
include W

theorem post_class (p : Entry.Post) (n : Nat) (f : Frame X) (s : St X) :
    runText (eval published R (n+10)) "PostClass" "neighbours" Src.postClass [.seen p] (f :: s) = .ok (.tag (classOf R p)) (f :: s) := by
  obtain ⟨t, ht⟩ := W.verdict p
  unfold classOf; rw [ht]; dsimp only
  simp only [Src.postClass]
  by_cases h1 : t = "BrandSafetyVerdict::HighRisk"
  · subst h1; steps [ht]
  by_cases h2 : t = "BrandSafetyVerdict::MediumRisk"
  · subst h2; steps [ht]
  by_cases h3 : t = "BrandSafetyVerdict::LowRisk"
  · subst h3; steps [ht]
  · steps [ht, h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]

/-! ### What an ad asks for -/

/-- The three questions about the risk level of an ad. Each gives some `bool`. -/
theorem asks_low (x : X) : ∃ b, ∀ (n : Nat) (f : Frame X) (s : St X), runText (eval published R (n+20)) "" "util" Src.isBsrLowAd [.load x] (f :: s) = .ok (.bool b) (f :: s) := by
  simp only [Src.isBsrLowAd]
  rcases W.control x with h | ⟨fs, hs, h, -, t, ht⟩
  · exact ⟨false, fun n f s => by steps [h]⟩
  · have look := borrowFields_free fs; rw [W.free h] at look
    by_cases h1 : t = "BrandSafetyRiskLevel::BsrLow"
    · subst h1; exact ⟨true, fun n f s => by steps [h, ht, leave_free, look, W.free h]⟩
    by_cases h2 : t = "BrandSafetyRiskLevel::BsrIas"
    · subst h2; exact ⟨true, fun n f s => by steps [h, ht, leave_free, look, W.free h]⟩
    · exact ⟨false, fun n f s => by steps [h, ht, leave_free, look, W.free h, h1, h2, Ne.symm h1, Ne.symm h2]⟩
theorem asks_high (x : X) : ∃ b, ∀ (n : Nat) (f : Frame X) (s : St X), runText (eval published R (n+20)) "" "util" Src.isBsrHighAd [.load x] (f :: s) = .ok (.bool b) (f :: s) := by
  simp only [Src.isBsrHighAd]
  rcases W.control x with h | ⟨fs, hs, h, -, t, ht⟩
  · exact ⟨_, fun n f s => by steps [h, binary]; rfl⟩
  · have look := borrowFields_free fs; rw [W.free h] at look
    exact ⟨_, fun n f s => by steps [h, ht, leave_free, look, W.free h, binary]; rfl⟩
theorem asks_ias (x : X) : ∃ b, ∀ (n : Nat) (f : Frame X) (s : St X), runText (eval published R (n+20)) "" "util" Src.isBsrIasAd [.load x] (f :: s) = .ok (.bool b) (f :: s) := by
  simp only [Src.isBsrIasAd]
  rcases W.control x with h | ⟨fs, hs, h, -, t, ht⟩
  · exact ⟨_, fun n f s => by steps [h, binary]; rfl⟩
  · have look := borrowFields_free fs; rw [W.free h] at look
    exact ⟨_, fun n f s => by steps [h, ht, leave_free, look, W.free h, binary]; rfl⟩

theorem asks_risk (p : Entry.Post) : ∃ a b, ∀ (n : Nat) (f : Frame X) (s : St X), runText (eval published R (n+20)) "" "util" Src.isHighRisk [.seen p] (f :: s) = .ok (.bool a) (f :: s) ∧
    runText (eval published R (n+20)) "" "util" Src.isMediumRisk [.seen p] (f :: s) = .ok (.bool b) (f :: s) := by
  obtain ⟨t, ht⟩ := W.verdict p
  simp only [Src.isHighRisk, Src.isMediumRisk]
  exact ⟨_, _, fun n f s => ⟨by steps [ht, binary]; rfl, by steps [ht, binary]; rfl⟩⟩

/-! ### Whether a post may stand next to an ad -/

/-- `BlockReason` -/
inductive Reason : Val X → Prop
  | low : Reason (.tag "BlockReason::LowRiskNeighbour")
  | handle (i : Nat) : Reason (.con "BlockReason::ExcludedHandle" [nat i])
  | keyword (w : String) : Reason (.con "BlockReason::ExcludedKeyword" [.str w])
abbrev blockV (p : Entry.Post) (v : Val X) : Val X := .struct "Block" [("tweet_id", nat p.tweetId), ("reason", v)]
/-- `Option<Block>` -/
def Blocks (p : Entry.Post) (v : Val X) : Prop := v = .none ∨ ∃ r, Reason r ∧ v = .some (blockV p r)

theorem low_block (x : X) (p : Entry.Post) : ∃ r, Blocks p r ∧ ∀ (n : Nat) (f : Frame X) (s : St X), runText (eval published R (n+30)) "" "util" Src.lowRiskBlock [.load x, .some (.seen p), .none] (f :: s) = .ok r (f :: s) := by
  obtain ⟨a, ha⟩ := asks_low W x
  obtain ⟨b, hb⟩ := asks_ias W x
  obtain ⟨t, ht⟩ := W.verdict p
  simp only [Src.lowRiskBlock]
  cases a with
  | false => exact ⟨.none, .inl rfl, fun n f s => by steps [ha]⟩
  | true =>
    by_cases h1 : t = "BrandSafetyVerdict::LowRisk"
    · subst h1
      exact ⟨_, .inr ⟨_, .low, rfl⟩, fun n f s => by steps [ha, hb, ht, flat, pickFirst, binary, same, beq_self_eq_true]⟩
    have h1' : (t == "BrandSafetyVerdict::LowRisk") = false := by simpa using h1
    cases b with
    | false => exact ⟨_, .inl rfl, fun n f s => by steps [ha, hb, ht, flat, pickFirst, binary, same, h1']⟩
    | true =>
      cases h2 : p.sfaScore with
      | none => exact ⟨_, .inl rfl, fun n f s => by steps [ha, hb, ht, flat, pickFirst, binary, same, h1', postField, h2]⟩
      | some z =>
        cases h3 : (R.floatOrder false z (R.convert false (R.literal 10 1)) == some .gt || R.floatOrder false z (R.convert false (R.literal 10 1)) == some .eq) with
        | true => exact ⟨_, .inl rfl, fun n f s => by steps [ha, hb, ht, flat, pickFirst, binary, same, h1', postField, h2, isOrder, compared, h3]⟩
        | false => exact ⟨_, .inr ⟨_, .low, rfl⟩, fun n f s => by steps [ha, hb, ht, flat, pickFirst, binary, same, h1', postField, h2, isOrder, compared, h3]⟩

theorem handle_blocks (x : X) (p : Entry.Post) : ∃ r, Blocks p r ∧ ∀ (n : Nat) (f : Frame X) (s : St X), runText (eval published R (n+30)) "" "util" Src.handleBlock [.load x, .some (.seen p), .none] (f :: s) = .ok r (f :: s) := by
  simp only [Src.handleBlock]
  rcases W.control x with h | ⟨fs, hs, h, hh, -⟩
  · exact ⟨.none, .inl rfl, fun n f s => by steps [h]⟩
  · have look := borrowFields_free fs; rw [W.free h] at look
    cases hs with
    | nil => exact ⟨.none, .inl rfl, fun n f s => by steps [h, hh, look, W.free h]⟩
    | cons u hs =>
      have seen := fieldOf_borrow "handles" fs
      rw [W.free h, hh] at seen
      simp only [Option.map, Val.borrow, borrows, Option.some.injEq, Val.list.injEq, List.cons.injEq] at seen
      have s1 := seen.1.symm
      have s2 := seen.2.symm
      let test : Val X → Bool := fun v => match v with | .int i _ => i != 0 && (match castTo R "i64" (.int i false) with | .ok (.int w _) => (u :: hs).any (same (.int w false)) | _ => false) | _ => false
      let ids := p.authorId :: p.retweetedUserId :: p.quotedUserId :: p.ancestorUsers
      have look2 : ∀ v ∈ (ids.map nat : List (Val X)), ∃ i : Nat, v = nat i := by simp only [List.mem_map]; rintro v ⟨i, -, rfl⟩; exact ⟨i, rfl⟩
      refine ⟨match (ids.map nat).find? test with | .some (.int i s) => .some (blockV p (.con "BlockReason::ExcludedHandle" [.int i s])) | _ => .none, ?_, fun n f s => ?_⟩
      · cases e : (ids.map nat).find? test with
        | none => exact .inl rfl
        | some v => obtain ⟨i, rfl⟩ := look2 v (List.mem_of_find?_eq_some e); exact .inr ⟨_, .handle i, rfl⟩
      · steps [h, hh, look, W.free h, flat, findMap, nats, s1, s2]
        rw [pickFirst_all test]
        · have e : (nat p.authorId :: nat p.retweetedUserId :: nat p.quotedUserId :: p.ancestorUsers.map nat : List (Val X)) = ids.map nat := rfl
          rw [e]
          cases e : (ids.map nat).find? test with
          | none => steps [ite_true]
          | some v => obtain ⟨i, rfl⟩ := look2 v (List.mem_of_find?_eq_some e); steps [ite_true]
        · intro v m
          obtain ⟨i, rfl⟩ := look2 v m
          by_cases h0 : (i : Int) = 0
          · steps [h0, test, bne_self_eq_false]
          · have h1 : ((i : Int) != 0) = true := by simpa using h0
            obtain ⟨w, hw⟩ := cast_id R i
            steps [h0, h1, test, hw, s1, s2]

/-- What `fit` can say: `Fit::Risk`, `Fit::Compatible`, or `Fit::Blocked` with a reason. -/
def Fits (p : Entry.Post) (v : Val X) : Prop := v = .tag "Fit::Risk" ∨ v = .tag "Fit::Compatible" ∨ ∃ r, Reason r ∧ v = .con "Fit::Blocked" [blockV p r]

/-- **The answer of `fit` depends on the ad and the post alone**, and not on the page around the post or on what was asked before. -/
theorem fit_any (x : X) (a b : Bool) (p : Entry.Post) : ∃ v, Fits p v ∧ ∀ {r : Ref} {m : Nat} {K : Val X → St X} (_ : Hole r m K) {ps : List Entry.Post} {ts : List (Val X)} (_ : Tokens R ps ts) {i : Nat} (_ : ps[i]? = some p) (n : Nat),
    ∃ ts', Tokens R ps ts' ∧ runText (eval published R (n+60)) "NeighbourChecker" "neighbours" Src.fit [.ref r, ruleV x a b, nat i] (K (checkerV ps ts)) = .ok v (K (checkerV ps ts')) := by
  obtain ⟨hi, me, hrisk⟩ := asks_risk W p
  obtain ⟨_, low, hl⟩ := low_block W x p
  obtain ⟨_, handle, hh⟩ := handle_blocks W x p
  have k := W.keywords x a b
  simp only [Src.fit]
  cases hi with
  | true => exact ⟨_, .inl rfl, fun {r m K} H {ps ts} Q {i} hp n => ⟨ts, Q, by steps [H.hits, H.len, inStack, H.far, H.far1, H.far2, hp, leave_rule, hrisk]⟩⟩
  | false =>
  by_cases hm : me = true ∧ b = false
  · obtain ⟨rfl, rfl⟩ := hm; exact ⟨_, .inl rfl, fun {r m K} H {ps ts} Q {i} hp n => ⟨ts, Q, by steps [H.hits, H.len, inStack, H.far, H.far1, H.far2, hp, leave_rule, hrisk]⟩⟩
  have go : (me && !b) = false := by cases me <;> cases b <;> simp_all
  rcases low with rfl | ⟨q, hq, rfl⟩
  · rcases handle with rfl | ⟨q, hq, rfl⟩
    · rcases k with k | ⟨fs, k, km⟩
      · exact ⟨_, .inr (.inl rfl), fun {r m K} H {ps ts} Q {i} hp n => ⟨ts, Q, by cases me <;> cases b <;> simp at go <;> steps [H.hits, H.len, inStack, H.far, H.far1, H.far2, hp, leave_rule, hrisk, hl, hh, k]⟩⟩
      · have fsf : borrowFields fs = fs := by have := congrArg Val.borrow k; rw [borrow_borrow, k] at this; simpa [Val.borrow] using this.symm
        have look : (textOf R p).borrow = textOf R p := borrow_borrow _
        have cached : ∀ {ps : List Entry.Post} {ts : List (Val X)} (_ : Tokens R ps ts) {i : Nat} (_ : ps[i]? = some p), ∃ t, ts[i]? = some t ∧ (ts.set i .moved)[i]? = .some .moved ∧ (t = .none ∨ t = .some (textOf R p)) := by
          intro ps ts Q i hp
          have at_ : i < ts.length := by have := Q.length; have := (List.getElem?_eq_some_iff.1 hp).1; omega
          refine ⟨ts[i], List.getElem?_eq_getElem at_, by simp [at_], ?_⟩
          rcases Q.each i _ (List.getElem?_eq_getElem at_) with e | ⟨p', hp', e⟩
          · exact .inl e
          · rw [hp] at hp'; injection hp' with hp'; subst hp'; exact .inr e
        rcases km (textOf R p) with km | ⟨w, km⟩
        · refine ⟨_, .inr (.inl rfl), fun {r m K} H {ps ts} Q {i} hp n => ⟨_, Q.set hp, ?_⟩⟩
          obtain ⟨t, ht, ht2, rfl | rfl⟩ := cached Q hp
          · unfold textOf at km ⊢; cases me <;> cases b <;> simp at go <;> steps [H.hits, H.len, H.deep2, inFields, inStack, H.far, H.far1, H.far2, hp, leave_rule, hrisk, hl, hh, k, km, inList_at _ ht, inList_at _ ht2, List.set_set, ↓run_writeWith, writeWith, fsf, borrow_borrow]
          · generalize textOf R p = v at *; cases me <;> cases b <;> simp at go <;> steps [H.hits, H.len, H.deep2, inFields, inStack, H.far, H.far1, H.far2, hp, leave_rule, hrisk, hl, hh, k, km, inList_at _ ht, inList_at _ ht2, List.set_set, ↓run_writeWith, writeWith, fsf, look]
        · refine ⟨_, .inr (.inr ⟨_, .keyword w, rfl⟩), fun {r m K} H {ps ts} Q {i} hp n => ⟨_, Q.set hp, ?_⟩⟩
          obtain ⟨t, ht, ht2, rfl | rfl⟩ := cached Q hp
          · unfold textOf at km ⊢; cases me <;> cases b <;> simp at go <;> steps [H.hits, H.len, H.deep2, inFields, inStack, H.far, H.far1, H.far2, hp, leave_rule, hrisk, hl, hh, k, km, inList_at _ ht, inList_at _ ht2, List.set_set, ↓run_writeWith, writeWith, fsf, borrow_borrow]
          · generalize textOf R p = v at *; cases me <;> cases b <;> simp at go <;> steps [H.hits, H.len, H.deep2, inFields, inStack, H.far, H.far1, H.far2, hp, leave_rule, hrisk, hl, hh, k, km, inList_at _ ht, inList_at _ ht2, List.set_set, ↓run_writeWith, writeWith, fsf, look]
    · exact ⟨_, .inr (.inr ⟨_, hq, rfl⟩), fun {r m K} H {ps ts} Q {i} hp n => ⟨ts, Q, by cases me <;> cases b <;> simp at go <;> steps [H.hits, H.len, inStack, H.far, H.far1, H.far2, hp, leave_rule, hrisk, hl, hh]⟩⟩
  · exact ⟨_, .inr (.inr ⟨_, hq, rfl⟩), fun {r m K} H {ps ts} Q {i} hp n => ⟨ts, Q, by cases me <;> cases b <;> simp at go <;> steps [H.hits, H.len, inStack, H.far, H.far1, H.far2, hp, leave_rule, hrisk, hl]⟩⟩

omit W in
variable (R) in
/-- **What X's `fit` answers for this ad and a page of this one post.** It is run from its text. -/
def fitOf (x : X) (a b : Bool) (p : Entry.Post) : Val X :=
  match runText (eval published R 60) "NeighbourChecker" "neighbours" Src.fit [.ref ⟨0, 0, []⟩, ruleV x a b, nat 0] [⟨[("checker", checkerV [p] [.none])], "", ""⟩] with | .ok v _ => v | _ => .unit

theorem fit_runs {r : Ref} {m : Nat} {K : Val X → St X} (H : Hole r m K) {ps : List Entry.Post} {ts : List (Val X)} (Q : Tokens R ps ts) (x : X) (a b : Bool) {i : Nat} {p : Entry.Post} (hp : ps[i]? = some p) (n : Nat) :
    ∃ ts', Tokens R ps ts' ∧ Fits p (fitOf R x a b p) ∧ runText (eval published R (n+60)) "NeighbourChecker" "neighbours" Src.fit [.ref r, ruleV x a b, nat i] (K (checkerV ps ts)) = .ok (fitOf R x a b p) (K (checkerV ps ts')) := by
  obtain ⟨v, c, e⟩ := fit_any W x a b p
  obtain ⟨_, -, one⟩ := e (hole_var [] [] "checker" "" "" []) (ps := [p]) (ts := [.none]) ⟨rfl, fun i t h => .inl (by cases i <;> simp at h; exact h.symm), rfl⟩ (i := 0) rfl 0
  have : fitOf R x a b p = v := by unfold fitOf; simp only [List.nil_append, List.length_nil] at one; rw [one]
  obtain ⟨ts', Q', e⟩ := e H Q hp n
  exact ⟨ts', Q', this ▸ c, by rw [this]; exact e⟩

/-- **The ad may stand next to the post**, by X's own `fit`. -/
def Fine (R : Reads X) (x : X) (a b : Bool) (p : Entry.Post) : Prop := fitOf R x a b p = .tag "Fit::Compatible"

theorem compatible_runs {r : Ref} {m : Nat} {K : Val X → St X} (H : Hole r m K) {ps : List Entry.Post} {ts : List (Val X)} (Q : Tokens R ps ts) (x : X) (a b : Bool) {i : Nat} {p : Entry.Post} (hp : ps[i]? = some p) (n : Nat) :
    ∃ v ts', Tokens R ps ts' ∧ (v = true → Fine R x a b p) ∧ runText (eval published R (n+65)) "NeighbourChecker" "neighbours" Src.compatible [.ref r, ruleV x a b, nat i] (K (checkerV ps ts)) = .ok (.bool v) (K (checkerV ps ts')) := by
  obtain ⟨ts', Q', c, e⟩ := fit_runs W (H.up ⟨[("self", .ref r), ("rules", ruleV x a b), ("post", nat i)], "NeighbourChecker", "neighbours"⟩) Q x a b hp (n + 2)
  simp only [Src.compatible]
  unfold Fine
  generalize fitOf R x a b p = f at *
  rcases c with rfl | rfl | ⟨q, -, rfl⟩
  · exact ⟨false, ts', Q', by simp, by steps [H.hits, H.len, inStack, H.far, leave_rule, ↓call_fit, e]⟩
  · exact ⟨true, ts', Q', fun _ => rfl, by steps [H.hits, H.len, inStack, H.far, leave_rule, ↓call_fit, e]⟩
  · exact ⟨false, ts', Q', by simp, by steps [H.hits, H.len, inStack, H.far, leave_rule, ↓call_fit, e]⟩

theorem class_runs {ps : List Entry.Post} {ts : List (Val X)} (Q : Tokens R ps ts) {i : Nat} {p : Entry.Post} (hp : ps[i]? = some p) (n : Nat) (f : Frame X) (s : St X) :
    runText (eval published R (n+20)) "NeighbourChecker" "neighbours" Src.classOf [checkerV ps ts, nat i] (f :: s) = .ok (.tag (classOf R p)) (f :: s) := by
  simp only [Src.classOf]; steps [post_class W, hp, Q.look]

/-- What `is_bsr_low_ad` and `is_bsr_high_ad` say of an ad. -/
def lowAd (R : Reads X) (x : X) : Bool := match runText (eval published R 20) "" "util" Src.isBsrLowAd [.load x] [⟨[], "", ""⟩] with | .ok (.bool b) _ => b | _ => false
def highAd (R : Reads X) (x : X) : Bool := match runText (eval published R 20) "" "util" Src.isBsrHighAd [.load x] [⟨[], "", ""⟩] with | .ok (.bool b) _ => b | _ => false
theorem low_says (x : X) (n : Nat) (f : Frame X) (s : St X) : runText (eval published R (n+20)) "" "util" Src.isBsrLowAd [.load x] (f :: s) = .ok (.bool (lowAd R x)) (f :: s) := by
  obtain ⟨b, h⟩ := asks_low W x; rw [h]; unfold lowAd; rw [h 0]
theorem high_says (x : X) (n : Nat) (f : Frame X) (s : St X) : runText (eval published R (n+20)) "" "util" Src.isBsrHighAd [.load x] (f :: s) = .ok (.bool (highAd R x)) (f :: s) := by
  obtain ⟨b, h⟩ := asks_high W x; rw [h]; unfold highAd; rw [h 0]

theorem rules_new (x : X) (n : Nat) (f : Frame X) (s : St X) : runText (eval published R (n+30)) "AdRules" "neighbours" Src.newRules [.load x] (f :: s) = .ok (ruleV x (lowAd R x) (highAd R x)) (f :: s) := by
  simp only [Src.newRules]; steps [low_says W, high_says W]

omit W in
theorem checker_new (ps : List Entry.Post) (n : Nat) (f : Frame X) (s : St X) :
    runText (eval published R (n+20)) "NeighbourChecker" "neighbours" Src.newChecker [.list (ps.map .seen)] (f :: s) = .ok (checkerV ps (List.replicate ps.length .none)) (f :: s) := by
  simp only [Src.newChecker]; steps [ite_true]
  rw [mapM_all (g := fun _ => .none)]
  · steps [List.map_const', List.length_map]
  · intro v m; obtain ⟨p, -, rfl⟩ := List.mem_map.1 m; steps [ite_true]

/-- **The ad `x` may stand next to the post `p`**: X's `fit`, run from its text with the rules that `AdRules::new` gives for this ad, answers `Fit::Compatible`. -/
def Beside (R : Reads X) (x : X) (p : Entry.Post) : Prop := Fine R x (lowAd R x) (highAd R x) p

omit W in
/-- `fit` answers `Fit::Risk` for a post with the verdict `HighRisk`, and for `MediumRisk` unless the ad has the risk level `BsrHigh`. -/
theorem fit_risk (x : X) (a b : Bool) (p : Entry.Post) (h : (R.method "brand_safety_verdict" (.seen p) []).borrow = .tag "BrandSafetyVerdict::HighRisk" ∨ (R.method "brand_safety_verdict" (.seen p) []).borrow = .tag "BrandSafetyVerdict::MediumRisk" ∧ b = false) :
    fitOf R x a b p = .tag "Fit::Risk" := by
  have run_ : ∀ {r : Ref} {m : Nat} {K : Val X → St X} (_ : Hole r m K) {ps : List Entry.Post} {ts : List (Val X)} {i : Nat} (_ : ps[i]? = some p) (n : Nat),
      runText (eval published R (n+60)) "NeighbourChecker" "neighbours" Src.fit [.ref r, ruleV x a b, nat i] (K (checkerV ps ts)) = .ok (.tag "Fit::Risk") (K (checkerV ps ts)) := by
    intro r m K H ps ts i hp n
    simp only [Src.fit]
    rcases h with h | ⟨h, rfl⟩
    · have hrisk : ∀ (n : Nat) (f : Frame X) (s : St X), runText (eval published R (n+20)) "" "util" Src.isHighRisk [.seen p] (f :: s) = .ok (.bool true) (f :: s) := by
        intro n f s; simp only [Src.isHighRisk]; steps [h, binary, same, beq_self_eq_true]
      steps [H.hits, H.len, inStack, H.far, H.far1, H.far2, hp, leave_rule, hrisk]
    · have hrisk : ∀ (n : Nat) (f : Frame X) (s : St X), runText (eval published R (n+20)) "" "util" Src.isHighRisk [.seen p] (f :: s) = .ok (.bool false) (f :: s) ∧
          runText (eval published R (n+20)) "" "util" Src.isMediumRisk [.seen p] (f :: s) = .ok (.bool true) (f :: s) := by
        intro n f s; simp only [Src.isHighRisk, Src.isMediumRisk]; exact ⟨by steps [h, binary, same]; rfl, by steps [h, binary, same, beq_self_eq_true]⟩
      steps [H.hits, H.len, inStack, H.far, H.far1, H.far2, hp, leave_rule, hrisk]
  have one := run_ (hole_var [] [] "checker" "" "" []) (ps := [p]) (ts := [.none]) (i := 0) rfl 0
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at one
  unfold fitOf; rw [one]

omit W in
/-- **No ad may stand next to a post with the verdict `HighRisk`**, and next to `MediumRisk` only an ad with the risk level `BsrHigh`. -/
theorem Beside.verdict {x : X} {p : Entry.Post} (h : Beside R x p) : (R.method "brand_safety_verdict" (.seen p) []).borrow ≠ .tag "BrandSafetyVerdict::HighRisk" ∧
    ((R.method "brand_safety_verdict" (.seen p) []).borrow = .tag "BrandSafetyVerdict::MediumRisk" → highAd R x = true) := by
  have no : fitOf R x (lowAd R x) (highAd R x) p ≠ .tag "Fit::Risk" := by
    intro e; unfold Beside Fine at h; rw [e] at h; simp at h
  refine ⟨fun e => no (fit_risk x _ _ p (.inl e)), fun e => ?_⟩
  cases hb : highAd R x with
  | true => rfl
  | false => exact absurd (fit_risk x _ _ p (.inr ⟨e, hb⟩)) no

/-- How many posts have the class `c`. -/
def count (R : Reads X) (c : String) (ps : List Entry.Post) : Nat := ps.countP fun p => classOf R p = c
abbrev countsV (R : Reads X) (ps : List Entry.Post) : Val X :=
  .struct "ClassCounts" [("safe", nat (count R "PostClass::Safe" ps)), ("low", nat (count R "PostClass::Low" ps)), ("medium", nat (count R "PostClass::Medium" ps))]

omit W in
theorem leave_counts (ps : List Entry.Post) : leave (countsV R ps) = countsV R ps := rfl

theorem counts_of (ps : List Entry.Post) (small_ : ps.length < 2 ^ 62) (n : Nat) (f : Frame X) (s : St X) :
    runText (eval published R (n+30)) "ClassCounts" "neighbours" Src.classCounts [.list (ps.map .seen)] (f :: s) = .ok (countsV R ps) (f :: s) := by
  simp only [Src.classCounts]; steps [ite_true]
  rw [loop_inv (fun i => ⟨[("counts", countsV R (ps.take i)), ("posts", .list (ps.map .seen))], "ClassCounts", "neighbours"⟩ :: f :: s) (by simp [count, nat]) ?_ rfl]
  · steps [List.length_map, List.take_length, leave_counts]
  · intro i v hv
    rw [List.getElem?_map] at hv
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hv
    have up : ∀ c, count R c (ps.take (i+1)) = count R c (ps.take i) + (if classOf R p = c then 1 else 0) := by
      intro c; unfold count; rw [List.take_add_one, hp]; simp [List.countP_append, List.countP_cons]
    have le : ∀ c, count R c (ps.take i) < 2 ^ 63 := fun c => by
      have := List.countP_le_length (p := fun p => decide (classOf R p = c)) (l := ps.take i)
      unfold count; simp at this ⊢; omega
    have one : ∀ c, (small ((count R c (ps.take i) : Int) + ((1 : Nat) : Int)) false : Res (Val X)) = .ok (nat (count R c (ps.take i) + 1)) := fun c => by
      have := le c; rw [small_nat (by omega) (by omega)]; rfl
    have one' : ∀ c, (small ((count R c (ps.take i) : Int) + 1) false : Res (Val X)) = .ok (nat (count R c (ps.take i) + 1)) := one
    show _ = Out.ok () (⟨[("counts", countsV R (ps.take (i+1))), ("posts", .list (ps.map .seen))], "ClassCounts", "neighbours"⟩ :: f :: s)
    unfold countsV; rw [up, up, up]
    rcases classOf_cases R p with h | h | h | h <;> rw [h] <;> steps [post_class W, h, inFields, one, one', Nat.add_zero]

end
end SlotProof
