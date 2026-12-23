import SlotProof.Assign

/-!
**`assign` from its first line to its result.**
-/
namespace SlotProof
open Bridge (Rs)
open BlenderProof ForYou

variable {X : Type} {R : Reads X} {place_ : X → Int} (W : Typed R place_)
include W

omit W in
theorem good_start (ps : List Entry.Post) (ads : List X) (slots : List Nat) {ds : List (Val X)} (free : ∀ w ∈ ds, Free w) :
    Good R ps ads slots ds.length 0 (⟨(List.range ps.length).map (·, false), [], count R "PostClass::Safe" ps, count R "PostClass::Low" ps, List.replicate ps.length .none, ds⟩ : Page X) := by
  have own : ((List.range ps.length).map (·, false)).map (·.1) = List.range ps.length := by simp [Function.comp_def]
  have c : ∀ c, count R c ps = ((List.range ps.length).map (·, false)).countP (freeOf R ps c) := by
    intro c
    unfold count
    rw [List.countP_map]
    suffices h : ∀ (qs pre : List Entry.Post), ps = pre ++ qs → qs.countP (fun p => decide (classOf R p = c)) = (List.range' pre.length qs.length).countP (freeOf R ps c ∘ (·, false)) by
      rw [List.range_eq_range']; exact h ps [] rfl
    intro qs
    induction qs with
    | nil => intros; rfl
    | cons q qs ih =>
      intro pre e
      have := ih (pre ++ [q]) (by rw [e]; simp)
      rw [List.length_append] at this
      rw [List.length_cons, List.range'_succ, List.countP_cons, List.countP_cons, this]
      have at_ : ps[pre.length]? = some q := by rw [e]; simp
      simp [freeOf, clsOf, at_]
  refine ⟨by unfold Page.org; rw [own], fun k o h => by simp at h, Nat.zero_le _, .nil, by simp, c _, c _, ?_, ⟨by simp, fun i t m => .inl (List.eq_of_mem_replicate (List.mem_of_getElem? m)), free_each.2 fun t m => by rw [List.eq_of_mem_replicate m]; rfl⟩, free, fun q j a h => by simp at h, rfl⟩
  unfold Page.org; rw [own]; simp only [moved, List.length_range]
  rw [List.countP_eq_zero.2]; · exact Nat.zero_le _
  intro k m; simp [List.mem_range.1 m]

/-- **`assign`, for any page, ads and slots.** It ends, and what it returns is a page for which `Good` holds. -/
theorem assign_runs {rd : Ref} {m : Nat} {D : Val X → St X} (H : Hole rd m D) {ps : List Entry.Post} {ads : List X} {slots : List Nat} {ds : List (Val X)} (over : String) (free : ∀ w ∈ ds, Free w) (hs : slots.length < 2 ^ 62) (inPage : ∀ a ∈ slots, a + 2 ≤ ps.length) (gaps : Gaps 3 slots) (hp : ps.length < 2 ^ 62) (ha : ads.length < 2 ^ 62) (n : Nat) :
    ∃ g : Page X, Good R ps ads slots ds.length ads.length g ∧
    runText (eval published R (n+200)) "" "slot_spread" Src.assign [.list (ps.map .seen), .list (ads.map .load), .list (slots.map nat), .tag over, .ref rd] (D (.list ds)) = .ok (.tup [.list (g.org.map nat), .list (g.placed.map nat)]) (D (.list g.ds)) := by
  simp only [Src.assign]
  sums [List.length_map, checker_new]
  rw [mapM_all (g := fun v => match v with | .load x => ruleV x (lowAd R x) (highAd R x) | _ => .none)]
  · have e1 : (small ((ads.length : Int) + 1) false : Res (Val X)) = .ok (nat (ads.length + 1)) := small_is (by omega) (by omega)
    sums [List.length_map, List.map_map, Function.comp_def, leave_rules, borrow_rules, e1, Val.copy, List.map_replicate, ↓run_range, items_upTo]
    generalize hL : loop _ _ _ = L
    let E : List Nat → St X := fun sa => ⟨[("sensitive_after", .list (sa.map nat)), ("rules", .list (rulesV R ads)), ("checker", checkerV ps (List.replicate ps.length .none)), ("n", nat ps.length), ("posts", .list (ps.map .seen)), ("ads", .list (ads.map .load)),
      ("slots", .list (slots.map nat)), ("overflow", .tag over), ("drops", .ref rd)], "", "slot_spread"⟩ :: D (.list ds)
    obtain ⟨_, rfl, sa, len, bound, rfl⟩ : ∃ t, L = .ok .unit t ∧ ∃ sa : List Nat, sa.length = ads.length + 1 ∧ (∀ v ∈ sa, v ≤ ((List.range ads.length).map (nat : Nat → Val X)).reverse.length) ∧ t = E sa := by
      rw [← hL]
      refine loop_ends (fun i t => ∃ sa : List Nat, sa.length = ads.length + 1 ∧ (∀ v ∈ sa, v ≤ i) ∧ t = E sa) ?_ ⟨List.replicate (ads.length + 1) 0, by simp, fun v m => by rw [List.eq_of_mem_replicate m]; omega, by simp only [E, List.map_replicate]; rfl⟩
      rintro i v hv _ ⟨sa, len, bound, rfl⟩
      obtain ⟨j, hj, rfl⟩ : ∃ j : Nat, j < ads.length ∧ v = nat j := by
        obtain ⟨j, m, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 (List.mem_of_getElem? hv)); exact ⟨j, List.mem_range.1 m, rfl⟩
      have hi : i < ads.length := by have := (List.getElem?_eq_some_iff.1 hv).1; simpa using this
      obtain ⟨u, hu⟩ : ∃ u, sa[j+1]? = some u := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨u', hu'⟩ : ∃ u, sa[j]? = some u := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨x, hx⟩ : ∃ x, ads[j]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hr : (rulesV R ads)[j]? = some (ruleV x (lowAd R x) (highAd R x)) := by rw [List.getElem?_map, hx]; rfl
      have ub := bound u (List.mem_of_getElem? hu)
      have e2 : (small ((j : Int) + 1) false : Res (Val X)) = .ok (nat (j + 1)) := small_is (by omega) (by omega)
      have hs : (sa.map (nat : Nat → Val X))[j]? = some (nat u') := by rw [List.getElem?_map, hu']; rfl
      cases hlow : lowAd R x with
      | false =>
        have e3 : (small ((u : Int) + 0) false : Res (Val X)) = .ok (nat u) := small_is (by omega) (by omega)
        sums [E, e2, e3, hu, borrow_rules, hr, hlow, inFields, inList_at _ hs, Bool.toNat_false, Left]
        exact ⟨sa.set j u, by simp [len], fun v m => by rcases List.mem_or_eq_of_mem_set m with m | rfl; exact Nat.le_succ_of_le (bound v m); omega, by simp only [List.map_set]⟩
      | true =>
        have e3 : (small ((u : Int) + 1) false : Res (Val X)) = .ok (nat (u + 1)) := small_is (by omega) (by omega)
        sums [E, e2, e3, hu, borrow_rules, hr, hlow, inFields, inList_at _ hs, Bool.toNat_true, Left]
        exact ⟨sa.set j (u+1), by simp [len], fun v m => by rcases List.mem_or_eq_of_mem_set m with m | rfl; exact Nat.le_succ_of_le (bound v m); omega, by simp only [List.map_set]⟩
    sums [E, counts_of W ps hp, leave_counts, leave_rules, borrow_rules, items_upTo, Val.copy, List.map_replicate, List.length_map, ↓run_range]
    generalize hL : loop _ _ _ = L
    let g0 : Page X := ⟨(List.range ps.length).map (·, false), [], count R "PostClass::Safe" ps, count R "PostClass::Low" ps, List.replicate ps.length .none, ds⟩
    have G0 : Good R ps ads slots ds.length 0 g0 := good_start ps ads slots free
    obtain ⟨_, rfl, g, G, rfl⟩ : ∃ t, L = .ok .unit t ∧ ∃ g, Good R ps ads slots ds.length ads.length g ∧ t = frameOf R rd ps ads slots over sa g :: D (.list g.ds) := by
      rw [← hL]
      have step : ∀ (i : Nat) (v : Val X), (ads.zipIdx.map (itemV R))[i]? = some v → ∀ t : St X, (∃ g, Good R ps ads slots ds.length i g ∧ t = frameOf R rd ps ads slots over sa g :: D (.list g.ds)) →
          Left (inBlock ((fun v : Val X => (do bindTo (.tup (.cons (.var "j") (.cons (.var "rule") .nil))) v; let _ ← eval published R (n+198) roundText; pure () : M X Unit)) v) t) (fun t => ∃ g, Good R ps ads slots ds.length (i+1) g ∧ t = frameOf R rd ps ads slots over sa g :: D (.list g.ds)) (fun t => ∃ g, Good R ps ads slots ds.length (ads.zipIdx.map (itemV R)).length g ∧ t = frameOf R rd ps ads slots over sa g :: D (.list g.ds)) fun _ _ => False := by
        rintro i v hv _ ⟨g, G, rfl⟩
        rw [List.getElem?_map] at hv
        obtain ⟨⟨x, k⟩, h, rfl⟩ := Option.map_eq_some_iff.1 hv
        obtain ⟨rfl, hx⟩ : k = i ∧ ads[i]? = some x := by rw [List.getElem?_zipIdx] at h; obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 h; simp at e; exact ⟨by omega, by rw [hy, e.1]⟩
        obtain ⟨g', G', o, ho, e⟩ := round_runs W H over hp hs ha inPage gaps len hx G n
        rw [e]; rcases ho with rfl | rfl <;> exact ⟨g', G', rfl⟩
      obtain ⟨t, e, q⟩ := loop_ends (fun i t => ∃ g, Good R ps ads slots ds.length i g ∧ t = frameOf R rd ps ads slots over sa g :: D (.list g.ds)) step (s := frameOf R rd ps ads slots over sa g0 :: D (.list ds)) ⟨g0, G0, rfl⟩
      refine ⟨t, ?_, by simpa using q⟩
      rw [← e]
      have l1 : (rulesV R ads).zipIdx.map (fun p => (.tup [nat p.2, p.1] : Val X)) = ads.zipIdx.map (itemV R) := by rw [List.zipIdx_map, List.map_map]; rfl
      rw [← l1]
      simp only [frameOf, assignEnv, g0, Page.org, Page.used, List.map_map, Function.comp_def, List.map_nil, List.map_id', List.map_const', List.length_range, List.map_replicate]
      rfl
    refine ⟨g, G, ?_⟩
    sums [frameOf, assignEnv]
    rw [List.map_map]; rfl
  · intro v h; obtain ⟨x, -, rfl⟩ := List.mem_map.1 h; sums [↓run_apply_fn, rules_new W]
end SlotProof
