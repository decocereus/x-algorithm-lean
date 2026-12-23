import SlotProof.Fit

/-!
**Where ads may go.** `page_capacity`, `safe_slot_estimate` and `spread_slots`, from their texts, for any number of posts and ads.
-/
namespace SlotProof
open Bridge (Rs)
open BlenderProof ForYou

variable {X : Type} (R : Reads X)

theorem small_is {z : Int} {k : Nat} (h : z = k) (h' : k < 2 ^ 64) : small z false = (.ok (nat k) : Res (Val X)) := by
  subst h; exact small_nat (by omega) (by omega)
theorem tdiv_nat (a b : Nat) : Int.tdiv (a : Int) (b : Int) = ((a / b : Nat) : Int) := rfl
theorem tmod_nat (a b : Nat) : Int.tmod (a : Int) (b : Int) = ((a % b : Nat) : Int) := rfl

theorem min_nat (a b : Nat) : min (a : Int) (b : Int) = ((min a b : Nat) : Int) := by omega
theorem max_nat (a b : Nat) : max (a : Int) (b : Int) = ((max a b : Nat) : Int) := by omega
theorem small33 : small 33 false = (.ok (.int 33 false) : Res (Val X)) := rfl
theorem write_push (l : List (Val X)) (v : Val X) : write "push" (.list l) [v] = .ok (.unit, .list (l ++ [v])) := by cases v <;> rfl
/-- `steps`, and the numbers that are known. -/
macro "sums" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| steps [$ls,*, tdiv_nat, tmod_nat, Int.reduceLT, Int.reduceLE, Int.reduceEq, Int.reduceAdd, Int.reduceMul, Int.reduceNeg, Int.natCast_zero, Int.natCast_one, nat, small33, ↓write_push, Option.isNone_none, Option.isNone_some, Option.isSome_none, Option.isSome_some, Src.minRequestedGap, Src.resultSize, Src.defaultSpacing, Src.minPostsForAds])

/-- `page_capacity` for `RESULT_SIZE` 35 -/
def capacity (spacing posts : Nat) : Nat := if posts < 2 ∨ spacing = 0 then 0 else min ((posts - 2) / spacing + 1) ((33 + spacing) / (spacing + 1))

theorem capacity_runs (g n : Nat) (hg : g < 2 ^ 63) (hn : n < 2 ^ 62) (k : Nat) (f : Frame X) (s : St X) :
    runText (eval published R (k+20)) "" "neighbours" Src.pageCapacity [nat g, nat n, nat 35] (f :: s) = .ok (nat (capacity g n)) (f :: s) := by
  simp only [Src.pageCapacity]
  by_cases h1 : n < 2
  · have h1' : (n : Int) < 2 := by omega
    sums [h1', capacity, h1]
  by_cases h2 : g = 0
  · subst h2; have h1' : ¬ (n : Int) < 2 := by omega
    sums [h1', capacity, h1]
  · have h1' : ¬ (n : Int) < 2 := by omega
    have h2' : ¬ (g : Int) = 0 := by omega
    have h3 : ¬ ((g + 1 : Nat) : Int) = 0 := by omega
    have d := Nat.div_le_self (n - 2) g
    have d' := Nat.div_le_self (33 + g) (g + 1)
    have e1 : (small ((n : Int) - 2) false : Res (Val X)) = .ok (nat (n - 2)) := small_is (by omega) (by omega)
    have e2 : (small (((n - 2) / g : Nat) + 1 : Int) false : Res (Val X)) = .ok (nat ((n - 2) / g + 1)) := small_is (by omega) (by omega)
    have e3 : (small (33 + (g : Int)) false : Res (Val X)) = .ok (nat (33 + g)) := small_is (by omega) (by omega)
    have e4 : (small ((g : Int) + 1) false : Res (Val X)) = .ok (nat (g + 1)) := small_is (by omega) (by omega)
    have e5 : (small (((n - 2) / g : Nat) : Int) false : Res (Val X)) = .ok (nat ((n - 2) / g)) := small_is rfl (by omega)
    have e6 : (small (((33 + g) / (g + 1) : Nat) : Int) false : Res (Val X)) = .ok (nat ((33 + g) / (g + 1))) := small_is rfl (by omega)
    sums [h1', h2', capacity, h1, h2, h3, e1, e2, e3, e4, e5, e6, min_nat, or_self]

/-! ## The places of the slots -/

/-- The gap that is used. -/
def gapOf (slots g room : Nat) : Nat := if slots ≤ 1 then g else max (min g (room / (slots - 1))) 3
/-- The place of slot `i`, with `per` more in each gap and one more in the last `rem`. -/
def slotAt (start slots g per rem i : Nat) : Nat := start + i * (g + per) + (i - (slots - rem))
/-- `spread_slots` -/
def spread (slots g shown start : Nat) : List Nat :=
  if shown < start + 2 then [] else
    let room := shown - start - 2
    let k := min slots (room / 3 + 1)
    if k = 0 then [] else
      let g' := gapOf k g room
      let more := room - (k - 1) * g'
      (List.range k).map (slotAt start k g' (more / k) (more % k))

theorem slotAt_next (start slots g per rem i : Nat) (_ : rem < slots) : slotAt start slots g per rem (i+1) = slotAt start slots g per rem i + (g + per + if slots - rem ≤ i then 1 else 0) := by
  unfold slotAt; rw [Nat.succ_mul]; split <;> omega

theorem gapOf_fits {k g room : Nat} (h : 0 < k) (h' : k ≤ room / 3 + 1) : (k - 1) * gapOf k g room ≤ room := by
  unfold gapOf
  by_cases h1 : k ≤ 1
  · rw [show k - 1 = 0 by omega]; omega
  · rw [ite_eq_right h1]
    have a : (k - 1) * (room / (k - 1)) ≤ room := Nat.mul_div_le ..
    have b : (k - 1) * 3 ≤ room := by omega
    rcases Nat.le_total (min g (room / (k - 1))) 3 with c | c
    · rw [Nat.max_eq_right c]; exact b
    · rw [Nat.max_eq_left c]; exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.min_le_right ..)) a

/-- **Each slot has a post above and one below among the posts that are not cut.** -/
theorem spread_fits {slots g shown start a : Nat} (h : a ∈ spread slots g shown start) : start ≤ a ∧ a + 2 ≤ shown := by
  unfold spread at h
  by_cases h0 : shown < start + 2
  · simp [h0] at h
  rw [ite_eq_right h0] at h; dsimp only at h
  by_cases h1 : min slots ((shown - start - 2) / 3 + 1) = 0
  · simp [h1] at h
  rw [ite_eq_right h1] at h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
  rw [List.mem_range] at hi
  generalize hk : min slots ((shown - start - 2) / 3 + 1) = k at *
  have fits := gapOf_fits (g := g) (room := shown - start - 2) (k := k) (by omega) (by omega)
  generalize gapOf k g (shown - start - 2) = g' at *
  generalize hm : shown - start - 2 - (k - 1) * g' = more at *
  have e := Nat.div_add_mod more k
  have l := Nat.mod_lt more (show 0 < k by omega)
  unfold slotAt
  generalize more / k = q at *
  generalize more % k = z at *
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have m : i * (g' + q) ≤ k * (g' + q) := Nat.mul_le_mul_right _ (by omega)
  simp only [Nat.succ_mul, Nat.add_sub_cancel, Nat.mul_add] at m e fits hm ⊢
  omega

theorem spread_length (slots g shown start : Nat) : (spread slots g shown start).length ≤ slots := by
  unfold spread; split
  · simp
  · dsimp only; split
    · simp
    · simp; omega

/-- `l` goes up by at least `d` at each step. -/
def Gaps (d : Nat) (l : List Nat) : Prop := l.Pairwise fun a b => a + d ≤ b

/-- **Two slots are at least three posts apart**, unless there is only one. -/
theorem spread_gaps (slots g shown start : Nat) : Gaps 3 (spread slots g shown start) := by
  unfold spread Gaps; split
  · simp
  · dsimp only; split
    · simp
    · rename_i h0 h1
      generalize hk : min slots ((shown - start - 2) / 3 + 1) = k at *
      rw [List.pairwise_map]
      refine List.pairwise_lt_range.imp_of_mem fun {i j} hi hj lt => ?_
      rw [List.mem_range] at hi hj
      have big : 3 ≤ gapOf k g (shown - start - 2) := by unfold gapOf; rw [ite_eq_right (by omega)]; omega
      unfold slotAt
      generalize gapOf k g (shown - start - 2) = g' at *
      generalize (shown - start - 2 - (k - 1) * g') / k = q
      have m : (i + 1) * (g' + q) ≤ j * (g' + q) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at m
      omega

/-! ### The text of `spread_slots` -/

theorem spread_runs (slots g shown start : Nat) (_ : slots < 2 ^ 62) (h2 : g < 2 ^ 63) (h3 : shown < 2 ^ 62) (h4 : start < 2 ^ 62) (n : Nat) (f : Frame X) (s : St X) :
    runText (eval published R (n+30)) "" "slot_spread" Src.spreadSlots [nat slots, nat g, nat shown, nat start] (f :: s) = .ok (.list ((spread slots g shown start).map nat)) (f :: s) := by
  simp only [Src.spreadSlots]
  have e1 : (small ((start : Int) + 2) false : Res (Val X)) = .ok (nat (start + 2)) := small_is (by omega) (by omega)
  by_cases h0 : shown < start + 2
  · have h0' : (shown : Int) < ((start + 2 : Nat) : Int) := by omega
    sums [e1, h0', spread, h0]
  · have h0' : ¬ (shown : Int) < ((start + 2 : Nat) : Int) := by omega
    have e2 : (small ((shown : Int) - (start : Int)) false : Res (Val X)) = .ok (nat (shown - start)) := small_is (by omega) (by omega)
    have e3 : (small (((shown - start : Nat) : Int) - 2) false : Res (Val X)) = .ok (nat (shown - start - 2)) := small_is (by omega) (by omega)
    have inside : ∀ a ∈ spread slots g shown start, a + 2 ≤ shown := fun a m => (spread_fits m).2
    unfold spread at inside ⊢; rw [ite_eq_right h0] at inside ⊢
    have hr : shown - start - 2 < 2 ^ 62 := by omega
    have hr' : shown - start - 2 + 2 ≤ shown := by omega
    generalize shown - start - 2 = room at *
    have e4 : (small ((room / 3 : Nat) : Int) false : Res (Val X)) = .ok (nat (room / 3)) := small_is rfl (by omega)
    have e5 : (small (((room / 3 : Nat) : Int) + 1) false : Res (Val X)) = .ok (nat (room / 3 + 1)) := small_is (by omega) (by omega)
    have t3 : ∀ a : Nat, Int.tdiv (a : Int) 3 = ((a / 3 : Nat) : Int) := fun _ => rfl
    dsimp only at inside ⊢
    have hk : min slots (room / 3 + 1) ≤ room / 3 + 1 := Nat.min_le_right ..
    generalize kk : min slots (room / 3 + 1) = k at *
    by_cases k0 : k = 0
    · subst k0
      sums [e1, h0', e2, e3, t3, e4, e5, min_nat, kk, Int.cast_ofNat_Int, List.map_nil]
    rw [ite_eq_right k0] at inside ⊢
    have k0'' : ¬ (k : Int) = 0 := by omega
    have fits := gapOf_fits (g := g) (by omega) hk
    generalize g1 : gapOf k g room = g' at *
    have big : g' < 2 ^ 63 := by rw [← g1]; unfold gapOf; split <;> omega
    have q0 : ((0 : Int) = (k : Int)) = False := by simp; omega
    have e6 : (small ((k : Int) - 1) false : Res (Val X)) = .ok (nat (k - 1)) := small_is (by omega) (by omega)
    have e7 : (small (((k - 1 : Nat) : Int) * (g' : Int)) false : Res (Val X)) = .ok (nat ((k - 1) * g')) := small_is (by rw [Int.natCast_mul]) (by omega)
    have e8 : max ((room : Int) - (((k - 1) * g' : Nat) : Int)) 0 = ((room - (k - 1) * g' : Nat) : Int) := by omega
    generalize hm : room - (k - 1) * g' = more at *
    have q := Nat.div_le_self more k
    have z := Nat.mod_lt more (show 0 < k by omega)
    have e9 : (small ((more / k : Nat) : Int) false : Res (Val X)) = .ok (nat (more / k)) := small_is rfl (by omega)
    have e10 : (small ((more % k : Nat) : Int) false : Res (Val X)) = .ok (nat (more % k)) := small_is rfl (by omega)
    have r : ((k : Int) - ((more % k : Nat) : Int)) = ((k - more % k : Nat) : Int) := by omega
    have e11 : (small ((k - more % k : Nat) : Int) false : Res (Val X)) = .ok (nat (k - more % k)) := small_is rfl (by omega)
    have inside : ∀ i < k, slotAt start k g' (more / k) (more % k) i + 2 ≤ shown := fun i h => inside _ (List.mem_map.2 ⟨i, List.mem_range.2 h, rfl⟩)
    have last := slotAt_next start k g' (more / k) (more % k)
    generalize ha : slotAt start k g' (more / k) (more % k) = place_ at *
    have a0 : place_ 0 = start := by rw [← ha]; unfold slotAt; omega
    have loops : ∀ (E : List (String × Val X)) (l : List (Val X)), E = [("remainder", nat (more % k)), ("per_gap", nat (more / k)), ("surplus", nat more), ("spacing", nat g'), ("slots", nat k), ("room", nat room), ("slots", nat slots), ("spacing", nat g), ("shown", nat shown), ("start", nat start)] →
        l = (List.range k).map nat → ∀ (m : Nat), loop (fun v => do
          bindTo (Rs.var "k") v
          let _ ← eval published R (m + 20) (.blk (.cons (.semi (.mcall (.var "above") "push" .nil (.cons (.var "index") .nil))) (.cons (.semi (.opAssign "+" (.var "index")
            (.bin "+" (.bin "+" (.var "spacing") (.var "per_gap")) (.call (.var "usize::from") (.cons (.bin ">=" (.var "k") (.bin "-" (.var "slots") (.var "remainder"))) .nil))))) .nil)))
          pure ()) l (⟨("index", nat start) :: ("above", .list []) :: E, "", "slot_spread"⟩ :: f :: s) = .ok .unit (⟨("index", nat (place_ k)) :: ("above", .list ((List.range k).map place_ |>.map nat)) :: E, "", "slot_spread"⟩ :: f :: s) := by
      intro E l hE hl m
      refine loop_inv (fun i => ⟨("index", nat (place_ i)) :: ("above", .list ((List.range i).map place_ |>.map nat)) :: E, "", "slot_spread"⟩ :: f :: s) (by simp [a0]) ?_ (by simp [hl])
      intro i v hv
      subst hE hl
      have hi : i < k := by have := (List.getElem?_eq_some_iff.1 hv).1; simpa using this
      rw [List.getElem?_map, List.getElem?_range hi] at hv
      injection hv with hv; subst hv
      have room_ := inside i hi
      have next := last i z
      show _ = Out.ok () (⟨("index", nat (place_ (i+1))) :: ("above", .list ((List.range (i+1)).map place_ |>.map nat)) :: _, "", "slot_spread"⟩ :: f :: s)
      rw [List.range_succ, List.map_append, List.map_append]
      have b1 : (small ((g' : Int) + ((more / k : Nat) : Int)) false : Res (Val X)) = .ok (nat (g' + more / k)) := small_is (by omega) (by omega)
      by_cases c : k - more % k ≤ i
      · have c' : ((k - more % k : Nat) : Int) ≤ (i : Int) := by omega
        rw [ite_eq_left c] at next
        have b2 : (small (((g' + more / k : Nat) : Int) + 1) false : Res (Val X)) = .ok (nat (g' + more / k + 1)) := small_is (by omega) (by omega)
        have b3 : (small ((place_ i : Int) + ((g' + more / k + 1 : Nat) : Int)) false : Res (Val X)) = .ok (nat (place_ (i+1))) := small_is (by omega) (by omega)
        sums [b1, b2, b3, r, e11, c', decide_true, Bool.toNat_true]
      · have c' : ¬ ((k - more % k : Nat) : Int) ≤ (i : Int) := by omega
        rw [ite_eq_right c] at next
        have b2 : (small (((g' + more / k : Nat) : Int) + 0) false : Res (Val X)) = .ok (nat (g' + more / k)) := small_is (by omega) (by omega)
        have b3 : (small ((place_ i : Int) + ((g' + more / k : Nat) : Int)) false : Res (Val X)) = .ok (nat (place_ (i+1))) := small_is (by omega) (by omega)
        sums [b1, b2, b3, r, e11, c', decide_false, Bool.toNat_false]
    by_cases k1 : k = 1
    · have q1 : ((1 : Int) = (k : Int)) = True := by simp; omega
      have : g' = g := by rw [← g1]; simp [gapOf, k1]
      subst this
      sums [e1, h0', e2, e3, t3, e4, e5, min_nat, kk, q0, q1, k0'', Int.cast_ofNat_Int, List.map_nil, e6, e7, e8, e9, e10, ↓run_range, items_upTo]
      rw [loops _ _ rfl rfl (n + 8)]
      sums [leave_nats]
    · have q1 : ((1 : Int) = (k : Int)) = False := by simp; omega
      have q2 : (((k - 1 : Nat) : Int) = 0) = False := by simp; omega
      have q3 := Nat.div_le_self room (k - 1)
      have e12 : (small ((room / (k - 1) : Nat) : Int) false : Res (Val X)) = .ok (nat (room / (k - 1))) := small_is rfl (by omega)
      have e13 : max ((min g (room / (k - 1)) : Nat) : Int) 3 = (g' : Int) := by rw [← g1]; unfold gapOf; rw [ite_eq_right (by omega)]; omega
      sums [e1, h0', e2, e3, t3, e4, e5, min_nat, kk, q0, q1, q2, k0'', Int.cast_ofNat_Int, List.map_nil, e6, e7, e8, e9, e10, e12, e13, ↓run_range, items_upTo]
      rw [loops _ _ rfl rfl (n + 8)]
      sums [leave_nats]

/-! ## How many slots the posts allow -/

/-- `safe_slot_estimate` -/
def estimate (R : Reads X) (ps : List Entry.Post) (ads : List X) : Nat :=
  min ((count R "PostClass::Safe" ps + count R "PostClass::Low" ps) / 2) (count R "PostClass::Safe" ps / 2 + ads.countP fun a => !lowAd R a) + min (ads.countP (highAd R)) (count R "PostClass::Medium" ps / 2)

/-- A test on ads, on the values of the evaluator. -/
def onAd (B : X → Bool) : Val X → Bool | .load x => B x | _ => false
theorem onAd_count (B : X → Bool) (ads : List X) : ((ads.map Val.load).filter (onAd B)).length = ads.countP B := by
  rw [List.filter_map, List.length_map, List.countP_eq_length_filter]; rfl

theorem count_le (c : String) (ps : List Entry.Post) : count R c ps ≤ ps.length := List.countP_le_length

variable {R} {place : X → Int} (W : Typed R place)
include W

theorem estimate_runs (ps : List Entry.Post) (ads : List X) (hp : ps.length < 2 ^ 62) (ha : ads.length < 2 ^ 62) (n : Nat) (f : Frame X) (s : St X) :
    runText (eval published R (n+40)) "" "neighbours" Src.safeSlotEstimate [.list (ps.map .seen), .list (ads.map .load)] (f :: s) = .ok (nat (estimate R ps ads)) (f :: s) := by
  have a := count_le R "PostClass::Safe" ps
  have b := count_le R "PostClass::Low" ps
  have c := count_le R "PostClass::Medium" ps
  have d : ads.countP (fun a => !lowAd R a) ≤ ads.length := List.countP_le_length
  have e : ads.countP (highAd R) ≤ ads.length := List.countP_le_length
  simp only [Src.safeSlotEstimate, estimate]
  generalize hL : count R "PostClass::Safe" ps = safe at *
  generalize hM : count R "PostClass::Low" ps = low at *
  generalize hN : count R "PostClass::Medium" ps = medium at *
  have t2 : ∀ a : Nat, Int.tdiv (a : Int) 2 = ((a / 2 : Nat) : Int) := fun _ => rfl
  have e1 : (small ((safe : Int) + (low : Int)) false : Res (Val X)) = .ok (nat (safe + low)) := small_is (by omega) (by omega)
  have e2 : (small (((safe + low) / 2 : Nat) : Int) false : Res (Val X)) = .ok (nat ((safe + low) / 2)) := small_is rfl (by omega)
  have e3 : (small ((safe / 2 : Nat) : Int) false : Res (Val X)) = .ok (nat (safe / 2)) := small_is rfl (by omega)
  have e4 : (small ((medium / 2 : Nat) : Int) false : Res (Val X)) = .ok (nat (medium / 2)) := small_is rfl (by omega)
  sums [counts_of W ps hp, leave_counts]
  rw [split_all (b := onAd fun x => !lowAd R x)]
  · sums [onAd_count, leave_counts]
    rw [split_all (b := onAd (highAd R))]
    · generalize ads.countP (fun a => !lowAd R a) = normal at *
      generalize hh : ads.countP (highAd R) = high at *
      have e5 : (small (((safe / 2 : Nat) : Int) + (normal : Int)) false : Res (Val X)) = .ok (nat (safe / 2 + normal)) := small_is (by omega) (by omega)
      have e6 : (small (((min ((safe + low) / 2) (safe / 2 + normal) : Nat) : Int) + ((min high (medium / 2) : Nat) : Int)) false : Res (Val X)) = .ok (nat (min ((safe + low) / 2) (safe / 2 + normal) + min high (medium / 2))) := small_is (by omega) (by omega)
      sums [onAd_count, hh, leave_counts, hL, hM, hN, e1, e2, e3, e4, t2, e5, min_nat, e6, Int.cast_ofNat_Int]
    · intro v m; obtain ⟨x, -, rfl⟩ := List.mem_map.1 m; sums [high_says W, onAd]
  · intro v m; obtain ⟨x, -, rfl⟩ := List.mem_map.1 m; sums [low_says W, onAd]

end SlotProof
