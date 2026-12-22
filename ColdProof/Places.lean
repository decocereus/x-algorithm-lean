import ColdProof.Lists

/-! `positions_among_nonzero`, `cold_start_target` and `pick_by_score`, run from source. -/
namespace ColdProof
open Bridge (Val FloatModel)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
variable {F : Type} (W : World F)

theorem zipIdx_flts (xs : List F) : (xs.map Val.flt).zipIdx = xs.zipIdx.map fun x => (.flt x.1, x.2) := by
  rw [List.zipIdx_map]; rfl

theorem enum_eq (xs : List F) : ((xs.map (Val.flt (F := F))).zipIdx.map fun p => Val.tup [.int .usize (p.2 : Nat), p.1]) =
    (List.range xs.length).map fun i => .tup [usz i, .flt (nth W xs i)] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have h : i < xs.length := by simpa using h1
    simp [nth, h, usz]

theorem nth_get (xs : List F) (i : Nat) (h : i < xs.length) : (xs.map (Val.flt (F := F)))[i]? = some (.flt (nth W xs i)) := by
  simp [nth, h]

theorem before_pre (h : Total W.fm) (xs : List F) : Preorder' (before W xs) :=
  (h.pre.flip.comap (nth W xs)).then nat_pre
theorem byScore_pre (h : Total W.fm) (xs : List F) : Preorder' (byScore W xs) :=
  (h.pre.comap (nth W xs)).then nat_pre
theorem byDraw_pre (h : Total W.fm) (draw : Nat → F) : Preorder' (byDraw W draw) :=
  (h.pre.flip.comap draw).then nat_pre

theorem compare_cast (a b : Nat) : compare (a : Int) (b : Int) = compare a b := by
  simp only [compare, compareOfLessAndEq, Int.ofNat_lt, Int.ofNat_inj]

theorem then_ordV (a b : Ordering) (s : Env F) (t : Nat) (one : Bool) :
    M.then_ W one (Bridge.ordV a) [.val (Bridge.ordV b)] s t = .ok (Bridge.ordV (a.then b)) s t := by
  cases a <;> cases b <;> rfl

theorem order_mem (xs : List F) (i : Nat) : i ∈ order W xs ↔ i < xs.length ∧ W.fm.eq (nth W xs i) (zero W) = false := by
  simp [order, (List.mergeSort_perm _ _).mem_iff]

theorem order_nodup (xs : List F) : (order W xs).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_range.filter _)

/-- The vector that the loop fills. -/
def filled (is : List Nat) (k : Nat) (v : List (Val F)) : List (Val F) :=
  (is.zipIdx k).foldl (fun v p => v.set p.1 (usz p.2)) v

theorem filled_eq (is : List Nat) (hn : is.Nodup) (k : Nat) (v : List (Val F)) (i : Nat) (hi : i < v.length) :
    (filled is k v)[i]? = some (match is.idxOf? i with | some j => usz (k + j) | none => v[i]) := by
  induction is generalizing k v with
  | nil => simp [filled, hi]
  | cons a is ih =>
    simp only [List.nodup_cons] at hn
    have := ih hn.2 (k + 1) (v.set a (usz k)) (by simpa using hi)
    simp only [filled, List.length_set, List.zipIdx_cons, List.foldl_cons] at this ⊢
    rw [this]
    by_cases e : a = i
    · subst e
      have : is.idxOf? a = none := List.idxOf?_eq_none_iff.mpr hn.1
      simp [this, List.idxOf?_cons]
    · have e' : (a == i) = false := by simpa using e
      cases c : is.idxOf? i <;> simp [c, List.idxOf?_cons, e, e', Nat.add_assoc, Nat.add_comm 1]

/-- `positions[i]`. -/
def position (xs : List F) (i : Nat) : Nat := (place W xs i).getD (2 ^ 64 - 1)

theorem fill_loop (f : Val F → Env F → Nat → Res F (Val F)) (rest : Env F) (t n : Nat)
    (hf : ∀ (v : List (Val F)) k i, v.length = n → i < n → f (.tup [usz k, usz i]) (("positions", .list v) :: rest) t =
      .ok (.tup []) (("positions", .list (v.set i (usz k))) :: rest) t) (is : List Nat) :
    ∀ (k : Nat) (v : List (Val F)), v.length = n → (∀ i ∈ is, i < n) →
      loop f (((is.map usz).zipIdx k).map fun p => .tup [.int .usize (p.2 : Nat), p.1]) (("positions", .list v) :: rest) t =
        .ok (.tup []) (("positions", .list (filled is k v)) :: rest) t := by
  induction is with
  | nil => intro k v _ _; rfl
  | cons i is ih =>
    intro k v hv hi
    have h1 := hf v k i hv (hi i (by simp))
    have h2 := ih (k + 1) (v.set i (usz k)) (by simpa using hv) (fun j hj => hi j (by simp [hj]))
    simp only [usz] at h1 h2 ⊢
    simp only [List.map_cons, List.zipIdx_cons, loop, h1, cold, h2]
    rfl

theorem positions_run (h : Total W.fm) (xs : List F) (t : Nat) :
    positionsFn W [flts xs] t = .ok (.tup [.list ((List.range xs.length).map fun i => usz (position W xs i)),
      usz (order W xs).length]) t := by
  simp only [positionsFn, cold, Src.positions, flts]
  simp [cold, enum_eq W]
  rw [filter_pure _ _ (fun i => !W.fm.eq (nth W xs i) (zero W)) _ _ _ (by
    intro i _; simp [enclose, cold, zero])]
  simp [cold]
  rw [map_pure _ _ (usz (F := F)) _ _ _ (by intro i _; simp [enclose, cold])]
  simp [cold]
  rw [sortV_enc (usz (F := F)) (before W xs) _ _ _ (before_pre W h xs)]
  · have e : ((List.range xs.length).filter fun i => !W.fm.eq (nth W xs i) (zero W)).mergeSort
        (fun a b => before W xs a b != .gt) = order W xs := rfl
    have l : ((List.range xs.length).filter fun i => !W.fm.eq (nth W xs i) (zero W)).length = (order W xs).length := by
      simp [order]
    rw [e]
    simp [cold, l]
    rw [fill_loop _ _ t xs.length (by
        intro v k i hv hi
        simp [round, cold, hv, hi]) (order W xs) 0 _ (by simp) (fun i hi => ((order_mem W xs i).mp hi).1)]
    simp [cold]
    apply List.ext_getElem?
    intro i
    by_cases hi : i < xs.length
    · have := filled_eq (F := F) (order W xs) (order_nodup W xs) 0
        (List.replicate xs.length (.int .usize 18446744073709551615)) i (by simpa using hi)
      rw [this]
      cases c : (order W xs).idxOf? i <;> simp [position, place, c, hi, usz]
    · have n1 : (List.range xs.length)[i]? = none := by simp; omega
      have n2 : ∀ (is : List Nat) k (v : List (Val F)), (filled is k v).length = v.length := by
        intro is
        induction is with
        | nil => intro k v; rfl
        | cons a is ih => intro k v; simpa [filled] using ih (k + 1) (v.set a (usz k))
      rw [List.getElem?_eq_none (by rw [n2]; simp; omega)]
      simp only [List.getElem?_map, n1, Option.map_none]
  · intro a ha b hb
    simp only [List.mem_filter, List.mem_range] at ha hb
    simp [cmpOf, enclose, cold, nth_get W xs a ha.1, nth_get W xs b hb.1, before, compare_cast, then_ordV,
      toOrd_ordV]

/-! ### The target -/

theorem target_run (h : Total W.fm) (p : Switches F) (langs : Option (List String)) (xs : List F) (t : Nat)
    (hs : ∀ lo hi, lo < hi → lo ≤ W.slot t lo hi ∧ W.slot t lo hi < hi) :
    let lo := slotLo p xs.length
    let hi := slotHi p xs.length
    targetFn W [knobs p langs, flts xs] t =
      if lo < hi then .ok (.some (.tup [usz (W.slot t lo hi), .flt (nth W (ranked W xs) (W.slot t lo hi))])) (t + 1)
      else .ok .none t := by
  intro lo hi
  have cut : ∀ a b : Nat, min (a : Int) (b : Int) = ((min a b : Nat) : Int) := fun a b => by omega
  simp only [targetFn, cold, Src.target, flts, knobs]
  simp [cold, cut]
  rw [sortV_enc (Val.flt (F := F)) (fun a b => W.fm.total b a) _ _ _ h.pre.flip]
  · have l1 : min p.slotMax xs.length = hi := rfl
    have l2 : min p.slotMin hi = lo := rfl
    have len : (ranked W xs).length = xs.length := by simp [ranked]
    have top : hi ≤ xs.length := Nat.min_le_right _ _
    by_cases c : lo < hi
    · have c' : ¬ hi ≤ lo := by omega
      have ⟨_, s2⟩ := hs lo hi c
      have g := nth_get W (ranked W xs) (W.slot t lo hi) (by omega)
      have e : (xs.mergeSort fun a b => W.fm.total b a != .gt) = ranked W xs := rfl
      simp [cold, c, c', e, len, cut, l1, l2, g]
    · have c' : hi ≤ lo := by omega
      simp [cold, c, c', cut, l1, l2]
  · intro a _ b _
    simp [cmpOf, enclose, cold, toOrd_ordV]

/-! ### The best score -/

theorem pick_run (xs : List F) (e : List Nat) (he : ∀ i ∈ e, i < xs.length) (t : Nat) :
    pickFn W [.list (e.map usz), flts xs] t = .ok (optV usz (best W xs e)) t := by
  simp only [pickFn, cold, Src.pickByScore, flts]
  cases e with
  | nil => simp [cold, best]
  | cons i e =>
    simp [cold]
    rw [show Val.int .usize (i : Int) = usz (F := F) i from rfl, maxBy_enc usz (byScore W xs)]
    · simp [cold, best]
    · intro a ha b hb
      simp [cmpOf, enclose, cold, nth_get W xs a (he a ha), nth_get W xs b (he b hb), byScore, compare_cast, then_ordV,
        toOrd_ordV]
end ColdProof
