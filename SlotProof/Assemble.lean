import SlotProof.Slots
import SlotProof.Mix

/-!
**`assemble`: posts and ads become one list, which is cut and numbered.** From its text, for any order of the posts and any places of the ads.
-/
namespace SlotProof
open Bridge (Rs)
open BlenderProof ForYou

variable {X : Type} {R : Reads X}

/-- A feed item, with its number. The number is unsigned until the last loop writes it. -/
def shownV (z : Int) (signed : Bool) : Shown X → Val X
  | .post p => placedAt z "Item::Post" (.post p) signed
  | .ad x => placedAt z "Item::Ad" (.load x) signed
abbrev zeroV : Shown X → Val X := shownV 0 false

theorem borrow_items (M : List (Shown X)) : borrows (M.map zeroV) = M.map fun m => (zeroV m).borrow := by rw [borrows_map, List.map_map]; rfl

theorem mapM_some (T : Texts) (ev : Rs → M X (Val X)) (l : List (Val X)) (s : St X) : mapM (fun v => applyTo T R ev (.tag "Some") [v]) l s = .ok (l.map .some) s :=
  mapM_all (fun _ _ => rfl)
theorem leave_loads (xs : List X) : leave (.list (xs.map .load) : Val X) = .list (xs.map .load) := leave_free (free_loads xs)

theorem flat_nothing {α : Type} (l : List α) : flat (l.map fun _ => (.none : Val X)) = some [] := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, flat, ih]; rfl

/-- `truncate_recording_drops`, if it cuts only posts and an ad is not last. -/
theorem truncate_runs {rd : Ref} {m : Nat} {D : Val X → St X} (H : Hole rd m D) (M : List (Shown X)) {L : Nat} {P : List Entry.Post} (cut : M.drop L = P.map .post) (last : ∀ x, (M.take L).getLast? ≠ some (.ad x))
    (hm : M.length < 2 ^ 62) (hL : L < 2 ^ 62) (rest : List (String × Val X)) (type file : String) (ds : List (Val X)) (n : Nat) :
    runText (eval published R (n+30)) "" "drops" Src.truncateRecordingDrops [.ref ⟨m, rest.length, []⟩, nat L, .ref rd] (⟨("items", .list (M.map zeroV)) :: rest, type, file⟩ :: D (.list ds)) =
      .ok .unit (⟨("items", .list ((M.take L).map zeroV)) :: rest, type, file⟩ :: D (.list ds)) := by
  simp only [Src.truncateRecordingDrops]
  have e1 : ((min (L : Int) (M.length : Int)).toNat) = min L M.length := by omega
  have e2 : min L M.length ≤ M.length := Nat.min_le_right ..
  have t : (M.map (zeroV : Shown X → Val X)).take (min L M.length) = (M.take L).map zeroV := by rw [← List.map_take, ← List.take_eq_take_min]
  have d : (M.map (zeroV : Shown X → Val X)).drop (min L M.length) = P.map fun p => placedAt 0 "Item::Post" (.post p) false := by
    rw [← List.map_drop, show M.drop (min L M.length) = M.drop L by rcases Nat.le_total L M.length with h | h; rw [Nat.min_eq_left h]; rw [Nat.min_eq_right h, List.drop_length, List.drop_eq_nil_of_le h], cut, List.map_map]; rfl
  have g : ((M.take L).map fun m => (zeroV m : Val X).borrow).getLast? = none ∨ ∃ p, ((M.take L).map fun m => (zeroV m : Val X).borrow).getLast? = some (placedAt 0 "Item::Post" (.seen p) false) := by
    rw [List.getLast?_map]
    cases h : (M.take L).getLast? with
    | none => exact .inl rfl
    | some m => cases m with
      | post p => exact .inr ⟨p, rfl⟩
      | ad x => exact (last x h).elim
  have b : borrows (P.map fun p => (placedAt 0 "Item::Post" (.post p) false : Val X)) = P.map fun p => placedAt 0 "Item::Post" (.seen p) false := by rw [borrows_map, List.map_map]; rfl
  rcases g with g | ⟨p, g⟩
  · sums [H.len, inStack, inEnv, borrow_items, List.length_map, e1, e2, t, d, g, b, opt]
    rw [mapM_all (g := fun _ => .none)]
    · sums [H.hits, H.len, H.far, H.far1, inStack, flat_nothing, items, List.append_nil]
    · intro v h; obtain ⟨p, -, rfl⟩ := List.mem_map.1 h; sums [H.len]
  · sums [H.len, inStack, inEnv, borrow_items, List.length_map, e1, e2, t, d, g, b, opt]
    rw [mapM_all (g := fun _ => .none)]
    · sums [H.hits, H.len, H.far, H.far1, inStack, flat_nothing, items, List.append_nil]
    · intro v h; obtain ⟨p, -, rfl⟩ := List.mem_map.1 h; sums [H.len]

/-! ## The three loops -/

/-- The ads that are in front of a place below `i` have been taken. -/
structure Rest (ps : List Entry.Post) (ads : List X) (B : List (Nat × Nat)) (order : List Nat) (i : Nat) (P A : List (Val X)) : Prop where
  lp : P.length = ps.length
  la : A.length = ads.length
  post : ∀ k p, ps[k]? = some p → k ∉ order.take i → P[k]? = some (.some (.post p))
  ad : ∀ k j x, (k, j) ∈ B → i ≤ k → ads[j]? = some x → A[j]? = some (.some (.load x))

abbrev beforeV (B : List (Nat × Nat)) : Val X := .list (B.map fun b => .tup [nat b.1, nat b.2])
abbrev atL (B : List (Nat × Nat)) (n : Nat) : List (Val X) := (List.range n).map fun k => opt ((adAt B k).map nat)

theorem leave_before (B : List (Nat × Nat)) : leave (beforeV B : Val X) = beforeV B := leave_free (free_each.2 fun v h => by obtain ⟨b, -, rfl⟩ := List.mem_map.1 h; rfl)
theorem free_at (B : List (Nat × Nat)) (n : Nat) : anyHolds true false (atL B n : List (Val X)) = false := free_each.2 fun v h => by obtain ⟨k, -, rfl⟩ := List.mem_map.1 h; cases adAt B k <;> rfl
theorem borrow_at (B : List (Nat × Nat)) (n : Nat) : borrows (atL B n : List (Val X)) = atL B n := looks_free _ (free_at B n)
theorem at_none (n : Nat) : (List.replicate n .none : List (Val X)) = atL [] n := by simp only [atL, adAt, List.find?_nil, Option.map_none, opt, List.map_const', List.length_range]
theorem at_set {B : List (Nat × Nat)} (up : B.Pairwise fun a b => a.1 < b.1 ∧ a.2 < b.2) {i : Nat} {b : Nat × Nat} (h : B[i]? = some b) (n : Nat) : (atL (B.take i) n : List (Val X)).set b.1 (.some (nat b.2)) = atL (B.take (i+1)) n := by
  have old : ∀ c ∈ B.take i, c.1 < b.1 := by
    intro c m
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem m
    rw [List.length_take] at hk
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
    rw [List.getElem_take]; exact (List.pairwise_iff_getElem.1 up k i (by omega) hi (by omega)).1
  refine List.ext_getElem? fun k => ?_
  rw [List.getElem?_set]
  by_cases l : k < n
  · have e1 : ∀ C : List (Nat × Nat), (atL C n : List (Val X))[k]? = some (opt ((adAt C k).map nat)) := fun C => by unfold atL; rw [List.getElem?_map, List.getElem?_range l]; rfl
    have e2 : (atL (B.take i) n : List (Val X)).length = n := by simp
    rw [e1, e1, e2, List.take_add_one, h, Option.toList_some]
    unfold adAt
    rw [List.find?_append]
    by_cases e : b.1 = k
    · subst e
      rw [List.find?_eq_none.2 fun c m => by have := old c m; simp; omega]
      simp [l, opt]
    · simp [e]
  · have e1 : ∀ C : List (Nat × Nat), (atL C n : List (Val X))[k]? = none := fun C => by rw [List.getElem?_eq_none_iff]; simp; omega
    rw [e1, e1]
    have : (atL (B.take i) n : List (Val X)).length = n := by simp
    rw [this]; split <;> simp; omega

/-- The text of the loop over the posts. -/
def placeText : Rs := match Src.assemble with
  | .fn _ _ _ (.blk (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons (.forE _ _ b) _))))))) => b
  | _ => .nil

theorem assemble_runs {rd : Ref} {m : Nat} {D : Val X → St X} (H : Hole rd m D) {ps : List Entry.Post} {ads : List X} {B : List (Nat × Nat)} {order : List Nat} {L : Nat} (perm : order.Perm (List.range ps.length)) (Q : Places B order.length ads.length)
    (early : ∀ b ∈ B, b.1 < L - B.length) (some_ : B.length ≤ L) (hp : ps.length < 2 ^ 61) (hL : L < 2 ^ 31) (ds : List (Val X)) (n : Nat) :
    runText (eval published R (n+60)) "" "neighbours" Src.assemble [.list (ps.map .post), .list (ads.map .load), .list (order.map nat), beforeV B, nat L, .ref rd] (D (.list ds)) =
      .ok (.list ((mix ps ads B (order.take (L - B.length))).zipIdx.map fun p => shownV p.2 true p.1)) (D (.list ds)) := by
  simp only [Src.assemble]
  generalize hgone : leave (.list (ps.map .post) : Val X) = gone
  sums [H.len, List.length_map, List.map_map, Val.copy, List.map_replicate, leave_loads, hgone, mapM_some, leave_before, at_none]
  let E1 : List (Val X) → St X := fun W => ⟨[("ad_at", .list W), ("ads", .list (ads.map (Val.some ∘ Val.load))), ("posts", .list (ps.map (Val.some ∘ Val.post))), ("posts", gone), ("ads", .list (ads.map .load)), ("order", .list (order.map nat)),
    ("ad_before", beforeV B), ("result_size", nat L), ("drops", .ref rd)], "", "neighbours"⟩ :: D (.list ds)
  generalize hL1 : loop _ _ _ = L1
  have l1 : L1 = .ok .unit (E1 (atL B order.length)) := by
    rw [← hL1]
    refine loop_inv (fun i => E1 (atL (B.take i) order.length)) rfl ?_ (by rw [List.length_map, List.take_length])
    intro i v hv
    rw [List.getElem?_map] at hv
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hv
    have ib := (Q.inside b (List.mem_of_getElem? hb)).1
    rw [← at_set Q.up hb]
    obtain ⟨w, hw⟩ : ∃ w, (atL (B.take i) order.length : List (Val X))[b.1]? = some w := ⟨_, List.getElem?_eq_getElem (by simpa using ib)⟩
    have ll : (atL (B.take i) order.length : List (Val X)).length = order.length := by simp
    generalize (atL (B.take i) order.length : List (Val X)) = W at *
    have ib' : b.1 < W.length := by omega
    sums [E1, H.len, borrows_length, ↓run_get_mut, ib', inList_at _ hw, inStack, inEnv, walk]
  subst l1
  have lo : order.length = ps.length := by have := perm.length_eq; simpa using this
  have e3 : (small ((order.length : Int) + (B.length : Int)) false : Res (Val X)) = .ok (nat (order.length + B.length)) := small_is (by omega) (by omega)
  sums [E1, H.len, e3, List.length_map]
  let E2 : List (Shown X) → List (Val X) → List (Val X) → List (Val X) → St X := fun M P A ds => ⟨[("items", .list (M.map zeroV)), ("ad_at", .list (atL B order.length)), ("ads", .list A), ("posts", .list P), ("posts", gone), ("ads", .list (ads.map .load)), ("order", .list (order.map nat)),
    ("ad_before", beforeV B), ("result_size", nat L), ("drops", .ref rd)], "", "neighbours"⟩ :: D (.list ds)
  generalize hL2 : loop _ _ _ = L2
  obtain ⟨P, A, rfl⟩ : ∃ P A, L2 = .ok .unit (E2 (mix ps ads B order) P A ds) := by
    rw [← hL2]
    have io : ∀ o ∈ order, o < ps.length := fun o h => List.mem_range.1 (perm.mem_iff.1 h)
    have nd : order.Nodup := perm.nodup_iff.2 List.nodup_range
    obtain ⟨t, e, P, A, -, rfl⟩ := loop_ends (X := X) (l := order.zipIdx.map fun p => .tup [nat p.2, nat p.1]) (body := fun v => do bindTo (.tup (.cons (.var "index") (.cons (.var "post") .nil))) v; let _ ← eval published R (n+58) placeText; pure ())
      (fun i t => ∃ P A, Rest ps ads B order i P A ∧ t = E2 (mix ps ads B (order.take i)) P A ds) (s := E2 [] (ps.map (Val.some ∘ Val.post)) (ads.map (Val.some ∘ Val.load)) ds) (by
        rintro i v hv _ ⟨P, A, G, rfl⟩
        rw [List.getElem?_map] at hv
        obtain ⟨⟨o, k⟩, h, rfl⟩ := Option.map_eq_some_iff.1 hv
        rw [List.getElem?_zipIdx] at h
        obtain ⟨o', ho, e⟩ := Option.map_eq_some_iff.1 h
        simp only [Nat.zero_add, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have hi := (List.getElem?_eq_some_iff.1 ho).1
        have oo := io o' (List.mem_of_getElem? ho)
        have fresh : o' ∉ order.take i := by
          intro m
          obtain ⟨k, hk, e⟩ := List.getElem_of_mem m
          rw [List.length_take] at hk; rw [List.getElem_take] at e
          have := (List.getElem?_eq_some_iff.1 ho).2
          have := (List.Nodup.getElem_inj nd).1 (e.trans this.symm); omega
        obtain ⟨p, hp'⟩ : ∃ p, ps[o']? = some p := ⟨_, List.getElem?_eq_getElem oo⟩
        have hP := G.post o' p hp' fresh
        have wa : (atL B order.length : List (Val X))[i]? = some (opt ((adAt B i).map nat)) := by unfold atL; rw [List.getElem?_map, List.getElem?_range hi]; rfl
        rw [mix_next ps ads B ho]
        simp only [placeText, Src.assemble]
        have set_ : ∀ {l : List (Val X)} {k v}, l[k]? = some v → ∀ w, (l.set k w)[k]? = some w := fun h w => by
          rw [List.getElem?_set, ite_eq_left rfl, ite_eq_left (List.getElem?_eq_some_iff.1 h).1]
        have hP2 := set_ hP .moved
        have take_ : order.take (i+1) = order.take i ++ [o'] := by rw [List.take_add_one, ho]; rfl
        have posts_ : ∀ k p, ps[k]? = some p → k ∉ order.take (i+1) → (P.set o' .none)[k]? = some (.some (.post p)) := by
          intro k p hk m
          rw [take_, List.mem_append, List.mem_singleton, not_or] at m
          rw [List.getElem?_set, ite_eq_right (Ne.symm m.2)]; exact G.post k p hk m.1
        cases c : adAt B i with
        | none =>
          rw [c] at wa
          sums [E2, H.len, borrow_at, wa, opt, ↓run_look_index, ↓run_if, inStack, inEnv, List.nil_append, walk, inList_at _ hP, inList_at _ hP2, List.set_set, cell, c, hp', Left, List.map_append]
          refine ⟨P.set o' .none, A, ⟨by rw [List.length_set]; exact G.lp, G.la, posts_, fun k j x h hk hx => G.ad k j x h (by omega) hx⟩, rfl⟩
        | some j =>
          rw [c] at wa
          have mj := (adAt_some Q.up).1 c
          have ij := (Q.inside _ mj).2
          obtain ⟨x, hx⟩ : ∃ x, ads[j]? = some x := ⟨_, List.getElem?_eq_getElem ij⟩
          have hA := G.ad i j x mj (Nat.le_refl _) hx
          have hA2 := set_ hA .moved
          sums [E2, H.len, borrow_at, wa, opt, ↓run_look_index, ↓run_if, inStack, inEnv, List.nil_append, walk, inList_at _ hP, inList_at _ hP2, inList_at _ hA, inList_at _ hA2, List.set_set, cell, c, hp', hx, Left, List.map_append, Option.bind_some, List.append_assoc]
          refine ⟨P.set o' .none, A.set j .none, ⟨by rw [List.length_set]; exact G.lp, by rw [List.length_set]; exact G.la, posts_, fun k j' y h hk hy => ?_⟩, rfl⟩
          have : j ≠ j' := by
            rintro rfl
            obtain ⟨u, hu, e1⟩ := List.getElem_of_mem mj
            obtain ⟨w, hw, e2⟩ := List.getElem_of_mem h
            have pw := List.pairwise_iff_getElem.1 Q.up
            rcases Nat.lt_trichotomy u w with l | rfl | l
            · have := (pw u w hu hw l).2; rw [e1, e2] at this; exact Nat.lt_irrefl _ this
            · rw [e1] at e2; simp only [Prod.mk.injEq] at e2; omega
            · have := (pw w u hw hu l).2; rw [e1, e2] at this; exact Nat.lt_irrefl _ this
          rw [List.getElem?_set, ite_eq_right this]; exact G.ad k j' y h (by omega) hy) ⟨ps.map (Val.some ∘ Val.post), ads.map (Val.some ∘ Val.load), ⟨List.length_map .., List.length_map .., fun k p h _ => by rw [List.getElem?_map, h]; rfl, fun k j x _ _ h => by rw [List.getElem?_map, h]; rfl⟩, by simp [mix]⟩
    refine ⟨P, A, ?_⟩
    rw [List.length_map, List.length_zipIdx, List.take_length] at e
    rw [← e]
    simp only [List.zipIdx_map, List.map_map, Function.comp_def]
    rfl
  obtain ⟨take_, drop_⟩ := mix_cut Q (fun o h => List.mem_range.1 (perm.mem_iff.1 h)) early some_ (ps := ps) (ads := ads)
  have ml := mix_length (ps := ps) Q (fun o h => List.mem_range.1 (perm.mem_iff.1 h))
  have t := truncate_runs H (R := R) (mix ps ads B order) drop_ (by rw [take_]; exact mix_last fun o h => List.mem_range.1 (perm.mem_iff.1 (List.mem_of_mem_take h))) (by omega) (by omega)
    [("ad_at", .list (atL B order.length)), ("ads", .list A), ("posts", .list P), ("posts", gone), ("ads", .list (ads.map .load)), ("order", .list (order.map nat)), ("ad_before", beforeV B), ("result_size", nat L), ("drops", .ref rd)] "" "neighbours" ds (n+27)
  rw [take_] at t
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_assoc] at t
  have short : (mix ps ads B (order.take (L - B.length))).length ≤ L := by rw [← take_, List.length_take]; exact Nat.min_le_left ..
  generalize mix ps ads B (order.take (L - B.length)) = M at *
  sums [E2, H.len, t, ↓run_iter_mut, borrows_length, List.length_map]
  let numL : Nat → List (Val X) := fun i => M.zipIdx.map fun p => if p.2 < i then shownV p.2 true p.1 else zeroV p.1
  let E3 : List (Val X) → St X := fun V => ⟨[("items", .list V), ("ad_at", .list (atL B order.length)), ("ads", .list A), ("posts", .list P), ("posts", gone), ("ads", .list (ads.map .load)), ("order", .list (order.map nat)),
    ("ad_before", beforeV B), ("result_size", nat L), ("drops", .ref rd)], "", "neighbours"⟩ :: D (.list ds)
  have start : (M.map zeroV : List (Val X)) = numL 0 := by
    simp only [numL, Nat.not_lt_zero, ite_false]
    refine List.ext_getElem? fun k => ?_
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_zipIdx]; cases M[k]? <;> rfl
  have fin : numL M.length = M.zipIdx.map fun p => shownV p.2 true p.1 := by
    refine List.map_congr_left fun p h => ?_
    have := List.snd_lt_of_mem_zipIdx h
    rw [ite_eq_left (by simpa using this)]
  rw [loop_inv (t := E3 (numL M.length)) (fun i => E3 (numL i)) (by rw [start]) ?_ (by simp [pointers])]
  · sums [E3, H.len, fin]
  · intro i v hv
    rw [List.getElem?_map] at hv
    obtain ⟨⟨r, k⟩, h, rfl⟩ := Option.map_eq_some_iff.1 hv
    rw [List.getElem?_zipIdx, pointers, List.getElem?_map] at h
    obtain ⟨r', h, e⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨k', h2, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h2
    simp only [List.length_range] at hi
    simp only [List.getElem_range, Nat.zero_add, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have w : wrap (i : Int) 32 true = i := by unfold wrap; simp; omega
    have at_ : (numL i)[i]? = some (zeroV M[i]) := by
      show (List.map _ _)[i]? = _
      rw [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem hi]; simp
    have up : numL (i+1) = (numL i).set i (shownV i true M[i]) := by
      refine List.ext_getElem? fun k => ?_
      rw [List.getElem?_set]
      show (List.map _ _)[k]? = if i = k then (if i < (List.map _ _).length then _ else _) else (List.map _ _)[k]?
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_zipIdx]
      by_cases c : i = k
      · subst c; simp [hi]
      · cases M[k]? with
        | none => simp [c]
        | some y => simp only [Option.map_some, Nat.zero_add]; rw [ite_eq_right c]; simp only [show k < i + 1 ↔ k < i by omega]
    rw [up]
    generalize numL i = V at *
    cases hm : M[i] with
    | post p => rw [hm] at at_; sums [E3, H.len, ↓to_i32, w, inStack, inEnv, List.nil_append, List.cons_append, walk, inList_at _ at_, shownV, inFields]
    | ad x => rw [hm] at at_; sums [E3, H.len, ↓to_i32, w, inStack, inEnv, List.nil_append, List.cons_append, walk, inList_at _ at_, shownV, inFields]

end SlotProof
