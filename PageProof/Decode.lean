import PageProof.Sorts
import PageProof.Normal

/-! The parsed `decoded_on_top` computes `deal` along `decodeOrder`. -/
namespace PageProof
open Bridge SelectorProof
variable {F : Type}

theorem byScore_run (W : World F) (x y : Option F) (s : Env F) :
    W.byScore [.val (oflt x), .val (oflt y)] s = .ok (ordV (scoreOrd W.fm (key W.fm x) (key W.fm y))) s := by
  simp only [scoreOrd, key]
  cases x <;> cases y <;> simp only [oflt, optV_none, optV_some, Option.getD_some, Option.getD_none] <;>
    (simp [World.byScore, Src.byScoreDesc.norm_eq, Src.byScoreDesc.tree, rust, infinities]; generalize Bridge.partialCmp W.fm _ _ = o; rcases o with _ | _ | _ | _ <;> simp [rust, ordV])

theorem scores_at (xs : List (Option F)) {i : Nat} (h : i < xs.length) : (xs.map oflt)[i]? = .some (oflt (scoreAt xs i)) := scoresV_at h

/-- A sort of positions as a method call. -/
theorem sort_call {W : World F} (S : SortFn F) {xs : List (Option F)} {f : Fun F} {l : List Nat} {n : Nat} {s : Env F}
    (hb : ∀ i ∈ l, i < xs.length) (h : ByScore W.fm xs (cmpOf f s)) (hr : readPl W.fm (n, []) s = .some (.list (l.map usz))) :
    sortMeth W.fm S [.val (.ref n []), .fn true f] s = match S (cmpOf f s) (l.map usz) with
      | .some us => match writePl W.fm (n, []) (.list us) s with
        | .some s' => .ok .unit s'
        | .none => .stuck "sort"
      | .none => .panic := by
  have : ((l.map usz).all fun a => (l.map usz).all fun b => (cmpOf f s a b).isSome) = true := by
    simp only [List.all_map, List.all_eq_true, Function.comp]
    exact fun a ha b hb' => by rw [h a b (hb a ha) (hb b hb')]; rfl
  simp only [sortMeth, hr, this, ite_true]; rfl

theorem range_enc (n : Nat) : (List.range' 0 n).map (fun i => (Val.int .usize (i : Nat) : Val F)) = (List.range n).map usz := by
  rw [List.range_eq_range']; rfl

/-- What a call of `decoded_on_top` gives. -/
def Decoded (W : World F) (xs : List (Option F)) (slots : List (Option Nat)) (s : Env F) (r : Res F (Val F)) : Prop :=
  (picked slots = [] ∧ r = .ok .none s) ∨
  (picked slots ≠ [] ∧ ¬ Clean W.fm xs ∧ r = .panic) ∨
  (picked slots ≠ [] ∧ ∃ by_, Sorted W.fm xs by_ ∧ r = .ok (.some (scoresV (deal xs by_ (decodeOrder by_ slots)))) s)

theorem slotted_enc (slots : List (Option Nat)) :
    catOptions ((slots.zipIdx.map fun p => p.1.map (·, p.2)).map (optV (pickV (F := F)))) = .some ((slotted slots).map pickV) := by
  unfold slotted
  generalize slots.zipIdx = l
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨s, i⟩ := p
    cases s <;> simp_all [catOptions]

/-- `is_picked[index] = true` for every pick. -/
theorem mark_run (f : Val F → Env F → Res F (Val F)) (st : List (Val F) → Env F) (ps : List (Nat × Nat)) (n : Nat)
    (hb : ∀ p ∈ ps, p.2 < n)
    (h : ∀ (D : List (Val F)) (p : Nat × Nat), p.2 < D.length → f (pickV p) (st D) = .ok .unit (st (D.set p.2 (.bool true)))) :
    forLoop f (ps.map pickV) (st (List.replicate n (.bool false))) =
      .ok .unit (st ((List.range n).map fun i => .bool ((ps.map (·.2)).contains i))) := by
  have e := forLoop_inv f pickV st (fun D (p : Nat × Nat) => D.set p.2 (.bool true))
    (fun D l => D.length = n ∧ ∀ q ∈ l, q.2 < n)
    (fun D q l i => ⟨h D q (by rw [i.1]; exact i.2 q List.mem_cons_self), by simpa using i.1, fun x hx => i.2 x (List.mem_cons_of_mem _ hx)⟩)
    ps (List.replicate n (.bool false)) ⟨by simp, hb⟩
  rw [e]
  have : ∀ (ps : List (Nat × Nat)) (D : List (Val F)) (i : Nat), (∀ p ∈ ps, p.2 < D.length) →
      (ps.foldl (fun D p => D.set p.2 (.bool true)) D)[i]? = if i ∈ ps.map (·.2) then .some (.bool true) else D[i]? := by
    intro ps
    induction ps with
    | nil => simp
    | cons p ps ih =>
      intro D i hb
      rw [List.foldl_cons, ih _ _ (fun q m => by simpa using hb q (List.mem_cons_of_mem _ m))]
      by_cases h1 : i ∈ ps.map (·.2)
      · rw [ite_eq_left h1, ite_eq_left (by simpa using .inr (by simpa using h1))]
      · by_cases h2 : i = p.2
        · subst h2; rw [ite_eq_right h1, ite_eq_left (by simp)]; simp [hb p List.mem_cons_self]
        · rw [ite_eq_right h1, ite_eq_right (by simp only [List.map_cons, List.mem_cons]; exact fun h => h.elim h2 h1), List.getElem?_set_ne (Ne.symm h2)]
  refine congrArg _ (congrArg st (List.ext_getElem? fun i => ?_))
  rw [this _ _ _ (by simpa using hb)]
  by_cases hi : i < n
  · by_cases m : i ∈ ps.map (·.2)
    · rw [ite_eq_left m]; simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, List.contains_iff_mem.mpr m]
    · rw [ite_eq_right m]
      have : (ps.map (·.2)).contains i = false := by simpa using m
      simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, this, List.getElem?_replicate, hi, ite_true]
  · rw [ite_eq_right (fun m => by obtain ⟨q, m', e⟩ := List.mem_map.mp m; exact hi (e ▸ hb q m'))]
    simp [hi]

/-- `out[order[r]] = scores[by_[r]]` for every `r`. -/
theorem place_run (f : Val F → Env F → Res F (Val F)) (st : List (Val F) → Env F) {xs : List (Option F)} {by_ order : List Nat}
    (D : List (Val F)) (hn : order.Nodup) (hb : ∀ i ∈ order, i < xs.length) (hl : by_.length = order.length) (hD : D.length = xs.length)
    (rest : ∀ i, i < xs.length → i ∉ order → D[i]? = .some (oflt (scoreAt xs i)))
    (h : ∀ (D : List (Val F)) (i r : Nat), i < D.length → r < by_.length →
      f (.tup [usz r, usz i]) (st D) = .ok .unit (st (D.set i (oflt (scoreAt xs (by_[r]?.getD 0)))))) :
    forLoop f ((order.map usz).zipIdx.map fun x => .tup [usz x.2, x.1]) (st D) = .ok .unit (st ((deal xs by_ order).map oflt)) := by
  have e := forLoop_inv f (fun p : Nat × Nat => .tup [usz p.2, usz p.1]) st
    (fun D p => D.set p.1 (oflt (scoreAt xs (by_[p.2]?.getD 0))))
    (fun D l => D.length = xs.length ∧ ∀ q ∈ l, q.1 < xs.length ∧ q.2 < by_.length)
    (fun D q l i => ⟨h D q.1 q.2 (by rw [i.1]; exact (i.2 q List.mem_cons_self).1) (i.2 q List.mem_cons_self).2, by simpa using i.1,
      fun x hx => i.2 x (List.mem_cons_of_mem _ hx)⟩)
    order.zipIdx D ⟨hD, fun q m => ⟨hb _ (List.fst_mem_of_mem_zipIdx m), by
      have := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp m)).1; omega⟩⟩
  rw [List.zipIdx_map, List.map_map]
  refine e.trans (congrArg _ (congrArg st ?_))
  exact fill_deal oflt D hn hb hl hD rest

theorem decoded_run {W : World F} (hU : UnstableSort W.unstable) (H : FloatLaws W.fm) (xs : List (Option F)) (slots : List (Option Nat))
    (hl : slots.length = xs.length) (s : Env F) :
    Decoded W xs slots s (W.decoded [.val (scoresV xs), .val (slotsV slots)] s) := by
  simp [World.decoded, World.decodedWith, scoresV, slotsV, Src.decodedOnTop.norm_eq, Src.decodedOnTop.tree, rust, -List.map_map]
  rw [List.zipIdx_map, List.map_map, mapF_eq _ _ (fun p : Option Nat × Nat => p.1.map (·, p.2)) (optV pickV)]
  · simp only [Res.lazy, bind_ok, slotted_enc, Option.map_some, need]
    by_cases he : picked slots = []
    · have e : slotted slots = [] := by
        have := congrArg List.length he
        simpa [picked] using this
      simp [e, rust]
      exact .inl ⟨he, rfl⟩
    · have e : ((slotted slots).map (pickV (F := F))).isEmpty = false := by
        rw [Bool.eq_false_iff]
        simp only [ne_eq, List.isEmpty_iff, List.map_eq_nil_iff]
        exact fun h => he (by simp [picked, h])
      simp only [rust, bind_ok]
      simp [e, rust, sortPairs, onList, sort_picks hU, -List.map_map]
      dsimp only [usz]
      simp [rust, -List.map_map]
      rw [sort_call W.unstable (W := W) (xs := xs) (l := List.range xs.length) (fun _ h => List.mem_range.mp h)]
      · generalize hc : cmpOf _ _ = c
        have hb : ByScore W.fm xs c := by
          rw [← hc]
          intro a b ha hb
          simp [cmpOf, rust, scores_at xs ha, scores_at xs hb, byScore_run, ixOrd, pairOrd, -List.getElem?_map]
        clear hc
        rcases sort_all hU H hb with ⟨nc, r⟩ | ⟨by_, so, r⟩
        · rw [r]; simp [rust]
          exact .inr (.inl ⟨he, nc, rfl⟩)
        · rw [r]
          refine .inr (.inr ⟨he, by_, so, ?_⟩)
          have pm : ∀ p ∈ (slotted slots).mergeSort slotLE, p.2 < xs.length := fun p m => by
            have := (List.getElem?_eq_some_iff.mp (slotted_mem.mp (List.mem_mergeSort.mp m))).1
            omega
          simp [rust, -List.map_map]
          dsimp only [usz]
          simp [rust, -List.map_map]
          rw [mark_run _ (fun D => [("is_picked", .list D), ("by_score", .list (by_.map usz)),
            ("picks", .list (((slotted slots).mergeSort slotLE).map pickV)), ("slots", .list (slots.map (optV u32))), ("scores", .list (xs.map oflt))])
            _ xs.length pm]
          · rw [show ((slotted slots).mergeSort slotLE).map (·.2) = picked slots from rfl]
            simp [rust, -List.map_map]
            rw [mapF_eq _ pickV (fun p => p.2) usz _ _ (by intro x _; simp [rust, pickV])]
            simp [rust, -List.map_map]
            rw [splitF_eq _ usz (fun i => !(picked slots).contains i) _ _ (by
              intro i m
              have hi := so.lt i m
              simp [rust, hi])]
            simp [rust, -List.map_map]
            dsimp only [usz]
            simp [rust, -List.map_map]
            have eo : (picked slots).map (usz (F := F)) ++ (by_.filter fun i => !decide (i ∈ picked slots)).map usz =
                (decodeOrder by_ slots).map usz := by
              simp [decodeOrder]
            rw [show ((slotted slots).mergeSort slotLE).map (·.2) = picked slots from rfl, eo]
            have pp := decodeOrder_perm so.nodup (slots := slots) (fun i => by rw [so.perm.mem_iff, hl, List.mem_range])
            rw [place_run _ (fun D => [("reranked", .list D), ("order", .list ((decodeOrder by_ slots).map usz)),
              ("is_picked", .list ((List.range xs.length).map fun i => .bool (decide (i ∈ picked slots)))), ("by_score", .list (by_.map usz)),
              ("picks", .list (((slotted slots).mergeSort slotLE).map pickV)), ("slots", .list (slots.map (optV u32))), ("scores", .list (xs.map oflt))])
              (xs := xs) (by_ := by_) (order := decodeOrder by_ slots) (List.replicate xs.length .none) (pp.nodup_iff.mpr so.nodup)
              (fun i m => so.lt i (pp.mem_iff.mp m)) pp.length_eq.symm (by simp)
              (fun i hi m => absurd (pp.mem_iff.mpr (so.perm.mem_iff.mpr (List.mem_range.mpr hi))) m)]
            · simp [rust, scoresV]
            · intro D i r hi hr
              have hx := so.lt _ (List.getElem_mem hr)
              simp [rust, hi, hr, scores_at xs hx, -List.getElem?_map]
          · intro D p hp
            simp [rust, pickV, hp]
      · intro a b ha hb
        simp [cmpOf, rust, scores_at xs ha, scores_at xs hb, byScore_run, ixOrd, pairOrd, -List.getElem?_map]
      · simp [rust, List.range_eq_range']
  · rintro ⟨x, i⟩ _
    cases x <;> simp [rust, pickV]
end PageProof
