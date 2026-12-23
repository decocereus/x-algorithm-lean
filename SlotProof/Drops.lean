import SlotProof.Pick

/-!
**The reports of ads that got no place.** `unplaceable_drop`, `unpaired_drop` and `low_risk_shortage_drop`, from their texts. Each gives some report, and none of them can fail or change the page.
-/
namespace SlotProof
open Bridge (Rs)
open BlenderProof ForYou

variable {X : Type} (R : Reads X)

/-- A value without a post in it. -/
abbrev Free (v : Val X) : Prop := v.holds true false = false

/-- `Option<Block>` -/
def Slot (v : Val X) : Prop := v = .none ∨ ∃ (p : Entry.Post) (q : Val X), Reason q ∧ v = .some (blockV p q)
/-- What `fit` says, for some post. -/
def SomeFit (v : Val X) : Prop := ∃ p, Fits p v

theorem reason_free {q : Val X} (h : Reason q) : Free q := by cases h <;> rfl
theorem fit_free {v : Val X} (h : SomeFit v) : Free v := by
  obtain ⟨p, rfl | rfl | ⟨q, hq, rfl⟩⟩ := h
  · rfl
  · rfl
  · have := reason_free hq; simp [Free, Val.holds, anyHolds, anyField] at this ⊢; exact this

theorem block_free (p : Entry.Post) {q : Val X} (h : Reason q) : Free (blockV p q) := by have := reason_free h; simp [Free, Val.holds, anyField] at this ⊢; exact this
theorem slot_free {v : Val X} (h : Slot v) : Free v := by
  rcases h with rfl | ⟨p, q, hq, rfl⟩
  · rfl
  · have := block_free p hq; simpa [Free, Val.holds] using this
theorem leave_block {p : Entry.Post} {q : Val X} (h : Reason q) : leave (blockV p q) = blockV p q := leave_free (block_free p h)

theorem unplaceable_runs {fits : List (Val X)} (hf : ∀ v ∈ fits, SomeFit v) (small_ : fits.length < 2 ^ 62) (x : X) (n : Nat) (s : St X) :
    ∃ w, Free w ∧ runText (eval published R (n+40)) "" "neighbours" Src.unplaceableDrop [.load x, .list fits] s = .ok w s := by
  have free : leave (.list fits : Val X) = .list fits := leave_free (by simp only [Val.holds]; exact free_each.2 fun v m => fit_free (hf v m))
  simp only [Src.unplaceableDrop]
  sums [free]
  generalize hL : loop _ _ _ = L
  obtain ⟨t, rfl, u, v, w, e, hu, hv, hw, he, rfl⟩ : ∃ t, L = .ok .unit t ∧ ∃ u v w e, Slot u ∧ Slot v ∧ Slot w ∧ e ≤ fits.length ∧ t = ⟨[("first", .list [u, v, w]), ("eligible", nat e), ("ad", .load x), ("fits", .list fits)], "", "neighbours"⟩ :: s := by
    rw [← hL]
    refine loop_ends (fun i t => ∃ u v w e, Slot u ∧ Slot v ∧ Slot w ∧ e ≤ i ∧ t = ⟨[("first", .list [u, v, w]), ("eligible", nat e), ("ad", .load x), ("fits", .list fits)], "", "neighbours"⟩ :: s) ?_ ⟨.none, .none, .none, 0, .inl rfl, .inl rfl, .inl rfl, by omega, rfl⟩
    rintro i f hi t ⟨u, v, w, e, hu, hv, hw, he, rfl⟩
    have hi' := (List.getElem?_eq_some_iff.1 hi).1
    have b1 : (small ((e : Int) + 1) false : Res (Val X)) = .ok (nat (e + 1)) := small_is (by omega) (by omega)
    obtain ⟨p, rfl | rfl | ⟨q, hq, rfl⟩⟩ := hf f (List.mem_of_getElem? hi)
    · sums [Left]; exact ⟨u, v, w, e, hu, hv, hw, by omega, rfl⟩
    · sums [b1, Left]; exact ⟨u, v, w, e + 1, hu, hv, hw, by omega, rfl⟩
    · have some_ : ∀ q : Val X, Reason q → Slot (.some (blockV p q)) := fun q h => .inr ⟨p, q, h, rfl⟩
      cases hq with
      | low =>
        rcases hu with rfl | ⟨p', q', hq', rfl⟩
        · sums [b1, Left, inList, leave_block (Reason.low)]; exact ⟨_, v, w, e + 1, some_ _ .low, hv, hw, by omega, rfl⟩
        · sums [b1, Left, inList, leave_block (Reason.low)]; exact ⟨_, v, w, e + 1, .inr ⟨p', q', hq', rfl⟩, hv, hw, by omega, rfl⟩
      | handle i =>
        rcases hv with rfl | ⟨p', q', hq', rfl⟩
        · sums [b1, Left, inList, leave_block (Reason.handle i)]; exact ⟨u, _, w, e + 1, hu, some_ _ (.handle i), hw, by omega, rfl⟩
        · sums [b1, Left, inList, leave_block (Reason.handle i)]; exact ⟨u, _, w, e + 1, hu, .inr ⟨p', q', hq', rfl⟩, hw, by omega, rfl⟩
      | keyword i =>
        rcases hw with rfl | ⟨p', q', hq', rfl⟩
        · sums [b1, Left, inList, leave_block (Reason.keyword i)]; exact ⟨u, v, _, e + 1, hu, hv, some_ _ (.keyword i), by omega, rfl⟩
        · sums [b1, Left, inList, leave_block (Reason.keyword i)]; exact ⟨u, v, _, e + 1, hu, hv, .inr ⟨p', q', hq', rfl⟩, by omega, rfl⟩
  have lf : leave (.list [u, v, w] : Val X) = .list [u, v, w] := by
    apply leave_free
    simp only [Val.holds, anyHolds, slot_free hu, slot_free hv, slot_free hw, Bool.or_false]
  by_cases h2 : (2 : Int) ≤ (e : Int)
  · rcases hu with rfl | ⟨p1, q1, r1, rfl⟩ <;> rcases hv with rfl | ⟨p2, q2, r2, rfl⟩ <;> rcases hw with rfl | ⟨p3, q3, r3, rfl⟩ <;>
      exact ⟨_, borrow_free _, by sums [lf, flat, h2, leave_block]; rfl⟩
  · rcases hu with rfl | ⟨p1, q1, r1, rfl⟩ <;> rcases hv with rfl | ⟨p2, q2, r2, rfl⟩ <;> rcases hw with rfl | ⟨p3, q3, r3, rfl⟩ <;>
      exact ⟨_, borrow_free _, by sums [lf, flat, h2, leave_block]; rfl⟩

/-- `map` with a function that changes the state, as long as `J` holds. -/
theorem mapM_keeps {f : Val X → M X (Val X)} {l : List (Val X)} (J : St X → Prop) (G : Val X → Prop) (h : ∀ v ∈ l, ∀ s, J s → ∃ w s', J s' ∧ G w ∧ f v s = .ok w s') {s : St X} (j : J s) :
    ∃ ws s', J s' ∧ (∀ w ∈ ws, G w) ∧ ws.length = l.length ∧ mapM f l s = .ok ws s' := by
  induction l generalizing s with
  | nil => exact ⟨[], s, j, by simp, rfl, rfl⟩
  | cons v l ih =>
    obtain ⟨w, s1, j1, g1, e1⟩ := h v (by simp) s j
    obtain ⟨ws, s2, j2, g2, len, e2⟩ := ih (fun v m => h v (by simp [m])) j1
    refine ⟨w :: ws, s2, j2, by simpa using ⟨g1, g2⟩, by simp [len], ?_⟩
    show (do let w ← f v; let ws ← mapM f l; pure (w :: ws) : M X (List (Val X))) s = _
    rw [run_bind, e1]; dsimp only; rw [run_bind, e2]; rfl

/-- The positions with their marks. -/
def marked (org : List Nat) (used : List Bool) : List (Nat × Bool) := org.zip used
abbrev markV (p : Nat × Bool) : Val X := .tup [nat p.1, .bool p.2]
theorem marked_list (org : List Nat) (used : List Bool) : ((org.map nat).zip (used.map .bool)).map (fun p => .tup [p.1, p.2]) = ((marked org used).map markV : List (Val X)) := by
  rw [List.zip_map, List.map_map]; rfl
def isFree : Val X → Bool | .tup [_, .bool t] => !t | _ => false

theorem call_tweet_id (ev : Rs → M X (Val X)) (e as : Rs) (v : Val X) (s : St X) : callText ev e as v "neighbours" Src.tweetId s =
    (do let vs ← args ev as; runText ev (typeOf v) "neighbours" Src.tweetId (v :: vs) : M X (Val X)) s := rfl
theorem tweet_id_runs {R : Reads X} {ps : List Entry.Post} {ts : List (Val X)} (Q : Tokens R ps ts) {i : Nat} {p : Entry.Post} (hp : ps[i]? = some p) (n : Nat) (s : St X) :
    runText (eval published R (n+20)) "NeighbourChecker" "neighbours" Src.tweetId [checkerV ps ts, .int i false] s = .ok (.int p.tweetId false) s := by
  simp only [Src.tweetId]; sums [hp, Q.look]

variable {R} {place_ : X → Int} (W : Typed R place_)
include W

theorem unpaired_runs {rc : Ref} {m : Nat} {K : Val X → St X} (H : Hole rc m K) {ps : List Entry.Post} {ts : List (Val X)} (Q : Tokens R ps ts) (x : X) (a b : Bool) {org : List Nat} {used : List Bool}
    (hp : ps.length < 2 ^ 62) (ho : ∀ k ∈ org, k < ps.length) (hl : org.length = ps.length) (n : Nat) :
    ∃ (w : Val X) (ts' : List (Val X)), Tokens R ps ts' ∧ Free w ∧
      runText (eval published R (n+100)) "" "slot_spread" Src.unpairedDrop [ruleV x a b, .ref rc, .list (org.map nat), .list (used.map .bool)] (K (checkerV ps ts)) = .ok w (K (checkerV ps ts')) := by
  simp only [Src.unpairedDrop]
  sums [marked_list, H.len]
  rw [split_all (b := isFree)]
  · sums [leave_rule]
    generalize hL : mapM _ _ _ = L
    obtain ⟨ws, _, ⟨ts', Q', rfl⟩, good, len, rfl⟩ : ∃ ws t, (∃ ts', Tokens R ps ts' ∧ t = ⟨[("rule", ruleV x a b), ("checker", .ref rc), ("organic", .list (org.map nat)), ("used", .list (used.map .bool))], "", "slot_spread"⟩ :: K (checkerV ps ts')) ∧
        (∀ w ∈ ws, SomeFit w) ∧ ws.length = (((marked org used).map markV : List (Val X)).filter isFree).length ∧ L = .ok ws t := by
      rw [← hL]
      refine mapM_keeps _ SomeFit ?_ ⟨ts, Q, rfl⟩
      rintro v hv _ ⟨ts1, Q1, rfl⟩
      obtain ⟨⟨k, t⟩, mk, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hv).1
      have hk := ho k (List.of_mem_zip mk).1
      obtain ⟨p, hp⟩ : ∃ p, ps[k]? = some p := ⟨_, List.getElem?_eq_getElem hk⟩
      obtain ⟨ts2, Q2, c, e⟩ := fit_runs W (H.up ⟨[("post", nat k), ("rule", ruleV x a b), ("checker", .ref rc), ("organic", .list (org.map nat)), ("used", .list (used.map .bool))], "", "slot_spread"⟩) Q1 x a b hp (n + 36)
      exact ⟨_, _, ⟨ts2, Q2, rfl⟩, ⟨p, c⟩, by sums [H.hits, H.len, inStack, H.far, leave_rule, ↓call_fit, e]⟩
    have l : ws.length < 2 ^ 62 := by
      have := List.length_filter_le isFree ((marked org used).map markV : List (Val X))
      have : (marked org used).length ≤ org.length := by unfold marked; rw [List.length_zip]; omega
      rw [List.length_map] at *; omega
    have fr : leave (.list ws : Val X) = .list ws := leave_free (by simp only [Val.holds]; exact free_each.2 fun v m => fit_free (good v m))
    obtain ⟨w, fw, e⟩ := unplaceable_runs R good l x (n + 58) (⟨[("fits", .list ws), ("rule", ruleV x a b), ("checker", .ref rc), ("organic", .list (org.map nat)), ("used", .list (used.map .bool))], "", "slot_spread"⟩ :: K (checkerV ps ts'))
    exact ⟨w, ts', Q', fw, by sums [leave_rule, fr, e]⟩
  · intro v h; obtain ⟨p, -, rfl⟩ := List.mem_map.1 h; sums [isFree, H.len]

theorem shortage_runs {ps : List Entry.Post} {ts : List (Val X)} (Q : Tokens R ps ts) (x : X) {org : List Nat} {used : List Bool} (ho : ∀ k ∈ org, k < ps.length) (n : Nat) (s : St X) :
    ∃ w : Val X, Free w ∧ runText (eval published R (n+60)) "" "slot_spread" Src.lowRiskShortageDrop [.load x, checkerV ps ts, .list (org.map nat), .list (used.map .bool)] s = .ok w s := by
  have lc : leave (checkerV ps ts) = checkerV ps ts := leave_free (by have := Q.free; have := free_seen (X := X) ps; simp_all [Val.holds, anyField])
  let test : Val X → Bool := fun v => match v with | .tup [.int i _, .bool t] => !t && (match ps[i.toNat]? with | some p => classOf R p == "PostClass::Low" | none => false) | _ => false
  simp only [Src.lowRiskShortageDrop]
  sums [marked_list]
  rw [pickFirst_all test]
  · cases e : ((marked org used).map markV : List (Val X)).find? test with
    | none => exact ⟨_, borrow_free _, by sums [ite_true]; rfl⟩
    | some v =>
      obtain ⟨⟨k, t⟩, mk, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e)
      have hk := ho k (List.of_mem_zip mk).1
      obtain ⟨p, hp⟩ : ∃ p, ps[k]? = some p := ⟨_, List.getElem?_eq_getElem hk⟩
      exact ⟨_, borrow_free _, by sums [↓call_tweet_id, tweet_id_runs Q hp, Q.look]; rfl⟩
  · intro v h
    obtain ⟨⟨k, t⟩, mk, rfl⟩ := List.mem_map.1 h
    have hk := ho k (List.of_mem_zip mk).1
    obtain ⟨p, hp⟩ : ∃ p, ps[k]? = some p := ⟨_, List.getElem?_eq_getElem hk⟩
    cases t <;> sums [↓call_class, class_runs W Q hp, Q.look, binary, same, test, hp]

end SlotProof
