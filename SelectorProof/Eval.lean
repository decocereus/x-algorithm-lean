import SelectorProof.Lists

/-! What the library calls and loops of `sort` do, stated without its text. -/
namespace SelectorProof
open Bridge
variable {F C : Type} {L : Link F} {enc : C → Val F} {score : C → F}

theorem rd_of {fm : FloatModel F} {s : Env F} {v : Val F} (h : isRef v = false) :
    rd fm s v = .some v := by
  cases v <;> first | rfl | simp [isRef] at h

def pairV (p : F × Nat) : Val F := .tup [.flt p.1, usz p.2]

/-! ## Comparators -/

theorem scoreOrd_swap (fm : FloatModel F) (x y : F) : scoreOrd fm y x = (scoreOrd fm x y).swap := by
  simp only [scoreOrd, Bridge.partialCmp]
  cases fm.le y x <;> cases fm.le x y <;> rfl

theorem scoreOrd_eq (fm : FloatModel F) (x y : F) : scoreOrd fm x y =
    if fm.le y x then (if fm.le x y then .eq else .lt) else if fm.le x y then .gt else .eq := by
  simp only [scoreOrd, Bridge.partialCmp]
  cases fm.le y x <;> cases fm.le x y <;> rfl

theorem scoreOrd_ne_gt (fm : FloatModel F) (x y : F) :
    (scoreOrd fm x y != .gt) = !(fm.le x y && !fm.le y x) := by
  simp only [scoreOrd, Bridge.partialCmp]
  cases fm.le y x <;> cases fm.le x y <;> rfl

/-- Without NaN the comparator accepts `x` before `y` exactly when `x` is at least `y`. -/
theorem scoreOrd_desc {fm : FloatModel F} (H : FloatLaws fm) {x y : F} (hx : fm.nan x = false)
    (hy : fm.nan y = false) : (scoreOrd fm x y != .gt) = fm.le y x := by
  rw [scoreOrd_ne_gt]
  have := H.total x y hx hy
  cases h1 : fm.le x y <;> cases h2 : fm.le y x <;> simp_all

/-- Without NaN, `pairOrd` accepts a pair before another exactly when `zipIdxLE` does. -/
theorem pairOrd_le {fm : FloatModel F} (H : FloatLaws fm) {score : C → F} {a b : C × Nat}
    (ha : fm.nan (score a.1) = false) (hb : fm.nan (score b.1) = false) :
    (pairOrd fm (score a.1, a.2) (score b.1, b.2) != .gt) = List.zipIdxLE (desc fm score) a b := by
  have h1 := H.total _ _ ha hb
  simp only [pairOrd, scoreOrd_eq, List.zipIdxLE, desc]
  have h2 : (compare a.2 b.2 != .gt) = decide (a.2 ≤ b.2) := by
    rcases Nat.lt_trichotomy a.2 b.2 with h | h | h
    · rw [Nat.compare_eq_lt.mpr h, decide_eq_true (by omega)]; rfl
    · rw [Nat.compare_eq_eq.mpr h, decide_eq_true (by omega)]; rfl
    · rw [Nat.compare_eq_gt.mpr h, decide_eq_false (by omega)]; rfl
  rcases Bool.eq_false_or_eq_true (fm.le (score a.1) (score b.1)) with u | u <;>
    rcases Bool.eq_false_or_eq_true (fm.le (score b.1) (score a.1)) with v | v <;>
    simp [u, v, h2] at h1 ⊢

/-- A comparator that computes `k` on encoded elements is total on a list if `k` is. -/
theorem totalOn_of {α : Type} (e : α → Val F) (c : Cmp F) (k : α → α → Ordering)
    (h : ∀ a b, c (e a) (e b) = .some (k a b)) (sw : ∀ a b, k b a = (k a b).swap) (l : List α) :
    totalOn c (l.map e) = true ↔ ∀ a ∈ l, ∀ b ∈ l, ∀ d ∈ l, (k a b != .gt) = true →
      (k b d != .gt) = true → (k a d != .gt) = true := by
  simp only [totalOn, List.all_map, Bool.and_eq_true, List.all_eq_true, Function.comp, h]
  constructor
  · rintro ⟨-, t⟩ a ha b hb d hd
    have := t a ha b hb d hd
    revert this
    generalize k a b = x; generalize k b d = y; generalize k a d = z
    cases x <;> cases y <;> cases z <;> decide
  · refine fun t => ⟨fun a _ b _ => ⟨rfl, by rw [sw a b, Option.map_some]; exact beq_self_eq_true _⟩,
      fun a ha b hb d hd => ?_⟩
    have := t a ha b hb d hd
    revert this
    generalize k a b = x; generalize k b d = y; generalize k a d = z
    cases x <;> cases y <;> cases z <;> decide

theorem map_mergeSort_of {α : Type} (e : α → Val F) (c : Cmp F) (k : α → α → Ordering)
    (h : ∀ a b, c (e a) (e b) = .some (k a b)) (l : List α) :
    (l.map e).mergeSort (fun a b => c a b != .some .gt) =
      (l.mergeSort fun a b => k a b != .gt).map e := by
  refine (List.map_mergeSort fun a _ b _ => ?_).symm
  rw [h]
  cases k a b <;> rfl

/-- What the pairs are after the unstable sort: positions break every tie, so only one order is left. -/
def ranked (fm : FloatModel F) (score : C → F) (cs : List C) : List (C × Nat) :=
  cs.zipIdx.mergeSort (List.zipIdxLE (desc fm score))

theorem ranked_fst (fm : FloatModel F) (score : C → F) (cs : List C) :
    (ranked fm score cs).map (·.1) = descending fm score cs := List.mergeSort_zipIdx

theorem ranked_perm (fm : FloatModel F) (score : C → F) (cs : List C) :
    (ranked fm score cs).Perm cs.zipIdx := List.mergeSort_perm _ _

theorem pairOrd_swap (fm : FloatModel F) (a b : F × Nat) : pairOrd fm b a = (pairOrd fm a b).swap := by
  have h : compare b.2 a.2 = (compare a.2 b.2).swap := (Nat.compare_swap a.2 b.2).symm
  simp only [pairOrd, scoreOrd_swap fm a.1 b.1, h]
  cases scoreOrd fm a.1 b.1 <;> simp

/-- `desc` with NaN last. It is a total preorder on everything and equals `desc` where no score is NaN. -/
def safe (fm : FloatModel F) (score : C → F) (a b : C) : Bool :=
  fm.nan (score b) || !fm.nan (score a) && desc fm score a b

theorem safe_trans {fm : FloatModel F} (H : FloatLaws fm) (score : C → F) (a b c : C)
    (h1 : safe fm score a b = true) (h2 : safe fm score b c = true) : safe fm score a c = true := by
  simp only [safe, desc, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at *
  rcases h2 with h2 | ⟨h2, h3⟩
  · exact .inl h2
  · rcases h1 with h1 | ⟨h1, h4⟩
    · rw [h1] at h2; cases h2
    · exact .inr ⟨h1, H.trans _ _ _ h3 h4⟩

theorem safe_total {fm : FloatModel F} (H : FloatLaws fm) (score : C → F) (a b : C) :
    (safe fm score a b || safe fm score b a) = true := by
  have := H.total (score a) (score b)
  simp only [safe, desc]
  cases h1 : fm.nan (score a) <;> cases h2 : fm.nan (score b) <;> simp_all
  exact this.symm

theorem mergeSort_same {α : Type} (p q : α → α → Bool) (l : List α)
    (h : ∀ a ∈ l, ∀ b ∈ l, p a b = q a b) : l.mergeSort p = l.mergeSort q := by
  simpa using List.map_mergeSort (r := p) (s := q) (f := id) (l := l) h

theorem descending_safe {fm : FloatModel F} {score : C → F} {cs : List C}
    (hn : ∀ c ∈ cs, fm.nan (score c) = false) :
    descending fm score cs = cs.mergeSort (safe fm score) :=
  mergeSort_same _ _ _ fun a ha b hb => by simp [safe, hn a ha, hn b hb]

theorem unstable_ranked {fm : FloatModel F} (H : FloatLaws fm) {U : SortFn F} (hU : UnstableSort U)
    (score : C → F) (cs : List C) (hn : ∀ c ∈ cs, fm.nan (score c) = false) (c : Cmp F)
    (h : ∀ a b, c (pairV a) (pairV b) = .some (pairOrd fm a b)) :
    U c ((cs.zipIdx.map fun p => (score p.1, p.2)).map pairV) =
      .some (((ranked fm score cs).map fun p => (score p.1, p.2)).map pairV) := by
  let g : C × Nat → F × Nat := fun p => (score p.1, p.2)
  have nn : ∀ p ∈ cs.zipIdx, fm.nan (score p.1) = false := fun p hp =>
    hn _ (List.fst_mem_of_mem_zipIdx hp)
  have dt : ∀ a b : C × Nat, a ∈ cs.zipIdx → b ∈ cs.zipIdx →
      (pairOrd fm (g a) (g b) != .gt) = List.zipIdxLE (desc fm score) a b :=
    fun a b ha hb => pairOrd_le H (nn a ha) (nn b hb)
  have tot : totalOn c ((cs.zipIdx.map g).map pairV) = true := by
    rw [totalOn_of pairV c (pairOrd fm) h (pairOrd_swap fm)]
    intro a ha b hb d hd
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp ha
    obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hb
    obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hd
    rw [dt a b ha' hb', dt b d hb' hd', dt a d ha' hd']
    exact List.zipIdxLE_trans (le := desc fm score) (fun a b c h1 h2 => H.trans _ _ _ h2 h1) a b d
  obtain ⟨l', e, pw⟩ := hU.sorts c _ tot
  rw [e, Option.some.injEq]
  have p1 := hU.keeps c _ _ e
  have p2 : ((cs.zipIdx.map g).map pairV).Perm (((ranked fm score cs).map g).map pairV) :=
    (((ranked_perm fm score cs).map g).map pairV).symm
  refine List.Perm.eq_of_pairwise (le := fun a b => (c a b != .some .gt) = true) ?_ pw ?_ (p1.trans p2)
  · intro x y hx hy h1 h2
    have hx := p1.mem_iff.mp hx
    have hy := p2.mem_iff.mpr hy
    simp only [List.mem_map] at hx hy
    obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hx
    obtain ⟨_, ⟨b, hb, rfl⟩, rfl⟩ := hy
    have q1 : (pairOrd fm (g a) (g b) != .gt) = true := by
      rw [h] at h1; revert h1; cases pairOrd fm (g a) (g b) <;> decide
    have q2 : (pairOrd fm (g b) (g a) != .gt) = true := by
      rw [h] at h2; revert h2; cases pairOrd fm (g b) (g a) <;> decide
    rw [dt _ _ ha hb] at q1
    rw [dt _ _ hb ha] at q2
    have i : a.2 = b.2 := by
      simp only [List.zipIdxLE] at q1 q2
      revert q1 q2
      cases desc fm score a.1 b.1 <;> cases desc fm score b.1 a.1 <;> simp <;> omega
    have ma := List.mem_zipIdx_iff_getElem?.mp ha
    have mb := List.mem_zipIdx_iff_getElem?.mp hb
    rw [i, mb] at ma
    rw [show a = b from Prod.ext (Option.some.inj ma).symm i]
  · rw [List.pairwise_map, List.pairwise_map]
    have e : ranked fm score cs = cs.zipIdx.mergeSort (List.zipIdxLE (safe fm score)) :=
      mergeSort_same _ _ _ fun a ha b hb => by simp [List.zipIdxLE, safe, nn a ha, nn b hb]
    have pw := List.pairwise_mergeSort (List.zipIdxLE_trans (safe_trans H score))
      (List.zipIdxLE_total (safe_total H score)) cs.zipIdx
    rw [← e] at pw
    refine pw.imp_of_mem fun {a b} ha hb h1 => ?_
    have ha := (ranked_perm fm score cs).mem_iff.mp ha
    have hb := (ranked_perm fm score cs).mem_iff.mp hb
    have q : (pairOrd fm (g a) (g b) != .gt) = true := by
      rw [dt a b ha hb]
      simpa [List.zipIdxLE, safe, nn a ha, nn b hb] using h1
    rw [h]
    revert q
    cases pairOrd fm (g a) (g b) <;> decide

/-! ## Library calls -/

theorem sortMeth_run {α : Type} (fm : FloatModel F) (S : SortFn F) (f : Fun F) (e : α → Val F)
    (k : α → α → Ordering) (xs : List α) (l : Nat) (p : List (Proj F)) (s : Env F)
    (h : ∀ a b, cmpOf f s (e a) (e b) = .some (k a b))
    (hr : readPl fm (l, p) s = .some (.list (xs.map e))) :
    sortMeth fm S [.val (.ref l p), .fn true f] s = match S (cmpOf f s) (xs.map e) with
      | .some us => match writePl fm (l, p) (.list us) s with
        | .some s' => .ok .unit s'
        | .none => .stuck "sort"
      | .none => .panic := by
  have : ((xs.map e).all fun a => (xs.map e).all fun b => (cmpOf f s a b).isSome) = true := by
    simp [h]
  simp only [sortMeth, hr, this, ite_true]
  rfl

theorem swapMeth_run {α : Type} (fm : FloatModel F) (e : α → Val F) (xs : List α) (i j l : Nat)
    (p : List (Proj F)) (s : Env F) (hr : readPl fm (l, p) s = .some (.list (xs.map e)))
    (hi : i < xs.length) (hj : j < xs.length) :
    swapMeth fm [.val (.ref l p), .val (usz i), .val (usz j)] s =
      match writePl fm (l, p) (.list ((swapAt xs i j).map e)) s with
        | .some s' => .ok .unit s'
        | .none => .stuck "swap" := by
  simp only [swapMeth, hr, idx_usz, List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.map_some, swapAt_eq hi hj, List.map_set]
  rfl

/-! ## The cycle swaps -/

/-- The swaps that the `while` loop makes for index `i`. -/
def spun (i : Nat) : Nat → List C → List Nat → List C × List Nat
  | 0, xs, D => (xs, D)
  | k+1, xs, D => match D[i]? with
    | .some d => if d = i then (xs, D) else spun i k (swapAt xs i d) (swapAt D i d)
    | .none => (xs, D)

/-- With enough fuel the loop ends, `i` is in place, and nothing that was in place has moved. -/
theorem spun_ok {T : List C} (i k : Nat) (xs : List C) (D : List Nat) (h : Routes T xs D)
    (hi : i < D.length) (hk : loose D < k) :
    Routes T (spun i k xs D).1 (spun i k xs D).2 ∧ (spun i k xs D).2[i]? = .some i ∧
      ∀ j : Nat, D[j]? = .some j → (spun i k xs D).2[j]? = .some j := by
  induction k generalizing xs D with
  | zero => omega
  | succ k ih =>
    obtain ⟨d, hd⟩ : ∃ d, D[i]? = .some d := ⟨_, List.getElem?_eq_getElem hi⟩
    simp only [spun, hd]
    by_cases hne : d = i
    · subst hne
      simp only [ite_true]
      exact ⟨h, hd, fun _ hj => hj⟩
    · simp only [hne, ite_false]
      obtain ⟨r, a, b⟩ := ih _ _ (h.swap hd) (by simpa using hi) (by have := h.fewer hd hne; omega)
      exact ⟨r, a, fun j hj => b j (h.fixed hd hne hj)⟩

theorem spin {T : List C} (f : Val F → Env F → Res F (Val F)) (st : List C → List Nat → Env F)
    (i : Nat) (k : Nat) (xs : List C) (D : List Nat) (h : Routes T xs D) (hi : i < D.length)
    (hk : loose D < k)
    (stop : ∀ xs D, D[i]? = .some i → f (.bool true) (st xs D) = .brk (st xs D))
    (go : ∀ xs D d, D[i]? = .some d → d ≠ i → i < D.length → d < D.length → i < xs.length → d < xs.length →
      f (.bool true) (st xs D) = .ok .unit (st (swapAt xs i d) (swapAt D i d))) :
    forLoop f (List.replicate k (.bool true) ++ [.bool false]) (st xs D) =
      .ok .unit (st (spun i k xs D).1 (spun i k xs D).2) := by
  induction k generalizing xs D with
  | zero => omega
  | succ k ih =>
    obtain ⟨d, hd⟩ : ∃ d, D[i]? = .some d := ⟨_, List.getElem?_eq_getElem hi⟩
    simp only [List.replicate_succ, List.cons_append, forLoop, spun, hd]
    by_cases hne : d = i
    · subst hne
      rw [stop xs D hd]; simp
    · have := h.bound i d hd
      have h1 := h.size
      have h2 := h.same
      rw [go xs D d hd hne hi (by omega) (by omega) (by omega)]
      simp only [hne, ite_false]
      exact ih _ _ (h.swap hd) (by simpa using hi) (by have := h.fewer hd hne; omega)

/-- The `for` loop over all indices leaves every element where it belongs. -/
theorem cycles {T : List C} (g : Val F → Env F → Res F (Val F)) (st : List C → List Nat → Env F)
    (k : Nat) (hk : T.length < k)
    (h : ∀ i xs D, Routes T xs D → i < D.length → loose D < k →
      g (usz i) (st xs D) = .ok .unit (st (spun i k xs D).1 (spun i k xs D).2))
    (m a : Nat) (xs : List C) (D : List Nat) (r : Routes T xs D) (hm : a + m = T.length)
    (hd : ∀ j, j < a → D[j]? = .some j) :
    forLoop g ((List.range' a m).map usz) (st xs D) = .ok .unit (st T (List.range T.length)) := by
  have hs := r.size
  induction m generalizing a xs D with
  | zero =>
    have hd : ∀ j, j < D.length → D[j]? = .some j := fun j hj => hd j (by omega)
    have e : D = List.range T.length := by
      refine List.ext_getElem? fun j => ?_
      by_cases hj : j < D.length
      · rw [hd j hj, List.getElem?_range (by omega)]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simpa using by omega)]
    rw [← r.done hd, r.done hd, ← e]
    rfl
  | succ m ih =>
    have fuel : loose D < k := by have := loose_le D; omega
    obtain ⟨r', fi, fs⟩ := spun_ok a k xs D r (by omega) fuel
    simp only [List.range'_succ, List.map_cons, forLoop, h a xs D r (by omega) fuel]
    refine ih (a + 1) _ _ r' (by omega) (fun j hj => ?_) r'.size
    by_cases hj' : j = a
    · subst hj'; exact fi
    · exact fs j (hd j (by omega))

theorem ge_usz (fm : FloatModel F) (a : Nat) (b : Nat) (s : Env F) :
    arithL fm ">=" (usz a) (.int .lit b) s = .ok (.bool (decide (b ≤ a))) s := by
  simp [arithL, usz, arith, unify]
theorem ge256 (fm : FloatModel F) (a : Nat) (s : Env F) :
    arithL fm ">=" (usz a) (.int .lit 256) s = .ok (.bool (decide (256 ≤ a))) s := ge_usz fm a 256 s
theorem ge64 (fm : FloatModel F) (a : Nat) (s : Env F) :
    arithL fm ">=" (usz a) (.int .lit 64) s = .ok (.bool (decide (64 ≤ a))) s := ge_usz fm a 64 s

theorem zip_enc (enc : C → Val F) (cs : List C) :
    (cs.map enc).zipIdx.map (fun (v, i) => Val.tup [.int .usize (i : Nat), v]) =
      cs.zipIdx.map fun p => Val.tup [usz p.2, enc p.1] := by
  rw [List.zipIdx_map, List.map_map]; rfl

theorem zip_enc' (enc : C → Val F) (cs : List C) :
    (cs.map enc).zipIdx.map (fun x => Val.tup [usz x.2, x.1]) =
      cs.zipIdx.map fun p => Val.tup [usz p.2, enc p.1] := zip_enc enc cs

theorem zip_pairs (score : C → F) (M : List (C × Nat)) :
    ((M.map fun p => (score p.1, p.2)).map pairV).zipIdx.map (fun x => Val.tup [usz x.2, x.1]) =
      M.zipIdx.map fun q => .tup [usz q.2, pairV (score q.1.1, q.1.2)] := by
  rw [List.map_map, List.zipIdx_map, List.map_map]; rfl

/-- The variables while the table is in use. -/
def state (enc : C → Val F) (order : Val F) (cs xs : List C) (D : List (Val F)) : Env F :=
  [("destinations", .list D), ("order", order), ("sorted", .list (xs.map enc)),
    ("candidates", .list (cs.map enc)), ("self", .ctor "Self" [])]

theorem state_eq (enc : C → Val F) (order : Val F) (cs xs : List C) (D : List (Val F)) :
    state enc order cs xs D =
      [("destinations", .list D), ("order", order), ("sorted", .list (xs.map enc)),
        ("candidates", .list (cs.map enc)), ("self", .ctor "Self" [])] := rfl

/-- `destinations[source] = target` for the ranked pairs fills in the table. -/
theorem fill_run (f : Val F → Env F → Res F (Val F)) (st : List (Val F) → Env F) (score : C → F) (M : List (C × Nat))
    (h : ∀ (D : List (Val F)) (p : C × Nat) (t : Nat), p.2 < D.length →
      f (.tup [usz t, pairV (score p.1, p.2)]) (st D) = .ok .unit (st (D.set p.2 (usz t))))
    (hp : (M.map (·.2)).Perm (List.range M.length)) :
    forLoop f (M.zipIdx.map fun q => .tup [usz q.2, pairV (score q.1.1, q.1.2)])
      (st (List.replicate M.length (.int .lit 0))) = .ok .unit (st ((table (M.map (·.2))).map usz)) := by
  have hb : ∀ q ∈ M.zipIdx, q.1.2 < M.length := fun q hq =>
    List.mem_range.mp (hp.mem_iff.mp (List.mem_map.mpr ⟨q.1, List.fst_mem_of_mem_zipIdx hq, rfl⟩))
  have e := forLoop_inv f (fun q : (C × Nat) × Nat => .tup [usz q.2, pairV (score q.1.1, q.1.2)]) st
    (fun D q => D.set q.1.2 (usz q.2)) (fun D l => D.length = M.length ∧ ∀ q ∈ l, q.1.2 < M.length)
    (fun D q l i => ⟨h D q.1 q.2 (by rw [i.1]; exact i.2 q List.mem_cons_self),
      by simpa using i.1, fun x hx => i.2 x (List.mem_cons_of_mem _ hx)⟩)
    M.zipIdx (List.replicate M.length (.int .lit 0)) ⟨by simp, hb⟩
  rw [e]
  have := fill_all (β := Val F) usz (.int .lit 0) (M.map (·.2)) (by simpa using hp)
  rw [List.zipIdx_map, List.foldl_map, List.length_map] at this
  exact congrArg _ (congrArg st this)

end SelectorProof
