import ScalaSource.Link
import ScalaSource.Run

/-! What the sealed library loops compute. -/
namespace ScalaSource
variable {F : Type}

theorem foldLL_spec {α β} {f : Ap F} (ea : α → Val F) (eb : β → Val F) (g : α → β → α)
    (hf : ∀ a b h, f [ea a, eb b] h = .ok (ea (g a b)) h) (l : List β) (a : α) (h : Heap F) :
    foldLL f (ea a) (l.map eb) h = .ok (ea (l.foldl g a)) h := by
  rw [foldLL_eq]
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp only [List.map, Raw.foldLL, hf, Res.bind, List.foldl, ih]

theorem mapL_spec {β} {f : Ap F} (eb g : β → Val F) (l : List β) {L} (hL : L = l.map eb)
    (h : Heap F) (hf : ∀ b ∈ l, f [eb b] h = .ok (g b) h) :
    mapL f L h = .ok (l.map g) h := by
  rw [mapL_eq, hL]; clear hL
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map, Raw.mapL, hf b (.head _), Res.bind, ih fun b hb => hf b (.tail _ hb)]

theorem forEach_spec {β σ} {f : Ap F} (eb : β → Val F) (H : σ → Heap F) (step : σ → β → σ)
    (l : List β) {L} (hL : L = l.map eb)
    (hf : ∀ b ∈ l, ∀ s, f [eb b] (H s) = .ok .unit (H (step s b))) (s : σ) :
    forEach f L (H s) = .ok .unit (H (l.foldl step s)) := by
  rw [forEach_eq, hL]; clear hL
  induction l generalizing s with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map, Raw.forEach, hf b (.head _), Res.bind, List.foldl]
    exact ih (fun b hb => hf b (.tail _ hb)) _

theorem filterL_spec {β} {f : Ap F} (eb : β → Val F) (p : β → Bool)
    (l : List β) {L} (hL : L = l.map eb)
    (h : Heap F) (hf : ∀ b h, f [eb b] h = .ok (.bool (p b)) h) :
    filterL f L h = .ok ((l.filter p).map eb) h := by
  rw [filterL_eq, hL]; clear hL
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map, Raw.filterL, hf, Res.bind, ih, asBool, List.filter]
    cases p b <;> rfl

theorem mergeSort_zip {α β} (k : α → β) (g : α → Val F) (le : β → β → Bool) (l : List α) :
    (((l.map k).zip (l.map g)).mergeSort fun a b => le a.1 b.1).map (·.2) =
      (l.mergeSort fun a b => le (k a) (k b)).map g := by
  have : (l.map k).zip (l.map g) = l.map fun a => (k a, g a) := by
    induction l <;> simp_all
  rw [this, ← List.map_mergeSort (r := fun a b => le (k a) (k b))]
  · simp
  · intros; rfl

theorem sortKeyed_spec {α} (fm : FloatModel F) (k : α → F) (g : α → Val F) (l : List α) :
    sortKeyed fm (l.map fun a => .flt (k a)) (l.map g) =
      some ((l.mergeSort fun a b => fm.cmp (k a) (k b) != .gt).map g) := by
  have hk : sameKind (l.map fun a => (.flt (k a) : Val F)) = true := by
    cases l <;> simp [sameKind]
  rw [sortKeyed_eq, Raw.sortKeyed, hk, Bool.cond_true]
  exact congrArg some (mergeSort_zip (fun a => .flt (k a)) g (keyLe fm) l)

theorem sortKeyed_int {α} (fm : FloatModel F) (b : Bool) (k : α → Int) (g : α → Val F) (l : List α) :
    sortKeyed fm (l.map fun a => .int b (k a)) (l.map g) =
      some ((l.mergeSort fun a b => decide (k a ≤ k b)).map g) := by
  have hk : sameKind (l.map fun a => (.int b (k a) : Val F)) = true := by
    cases l <;> simp [sameKind]
  rw [sortKeyed_eq, Raw.sortKeyed, hk, Bool.cond_true]
  exact congrArg some (mergeSort_zip (fun a => .int b (k a)) g (keyLe fm) l)

theorem loop_stop {c b : Heap F → Res F (Val F)} {w h h'} (hc : c h = .ok (.bool false) h') :
    loop c b (w+1) h = .ok .unit h' := by
  rw [loop_eq]; simp only [Raw.loop, hc, Res.bind, asBool, Bool.cond_false]

theorem loop_go {c b : Heap F → Res F (Val F)} {w h h' h'' v} (hc : c h = .ok (.bool true) h')
    (hb : b h' = .ok v h'') : loop c b (w+1) h = loop c b w h'' := by
  rw [loop_eq]; simp only [Raw.loop, hc, hb, Res.bind, asBool, Bool.cond_true]

theorem loop_ret {c b : Heap F → Res F (Val F)} {w h h' h'' v} (hc : c h = .ok (.bool true) h')
    (hb : b h' = .ret v h'') : loop c b (w+1) h = .ret v h'' := by
  rw [loop_eq]; simp only [Raw.loop, hc, hb, Res.bind, asBool, Bool.cond_true]

theorem wrap_id {n : Int} (h0 : 0 ≤ n) (h : n < 2^31) : wrap false n = n := by
  simp only [wrap, Bool.cond_false]; omega

theorem nth_map {α} (f : α → Val F) (l : List α) (i : Nat) (h : i < l.length) :
    nth (l.map f) (i : Int) = some (f l[i]) := by
  simp [nth_eq, h]

theorem nth_map0 {α} (f : α → Val F) (l : List α) (i : Nat) (h : i < l.length) :
    nth (l.map f) (0 + (i : Int)) = some (f l[i]) := by
  rw [Int.zero_add, nth_map f l i h]

theorem ltI_t {a b : Int} (h : a < b) : ltI a b = true := by simp [ltI_eq, h]
theorem ltI_f {a b : Int} (h : b ≤ a) : ltI a b = false := by simp [ltI_eq]; omega

theorem eqI_t {a b : Int} (h : a = b) : eqI a b = true := by simp [eqI_eq, h]

/-! ## Hash maps from `Long` -/

/-- A Scala map whose keys are `Long` and whose values are `f` of ours. -/
def encM {α} (f : α → Val F) (m : List (Int × α)) : List (Val F × Val F) :=
  m.map fun e => (.int true e.1, f e.2)

def getA {α} (k : Int) : List (Int × α) → Option α
  | [] => none
  | (x, v) :: t => bif eqI x k then some v else getA k t

def putA {α} (k : Int) (v : α) : List (Int × α) → List (Int × α)
  | [] => [(k, v)]
  | (x, u) :: t => bif eqI x k then (x, v) :: t else (x, u) :: putA k v t

theorem lookupK_enc {α} (f : α → Val F) (m : List (Int × α)) (k : Int) (l : Bool) :
    lookupK (.int l k) (encM f m) = (getA k m).map f := by
  rw [lookupK_eq]
  induction m with
  | nil => rfl
  | cons e m ih =>
    simp only [encM, List.map, Raw.lookupK, keyEq, getA] at ih ⊢
    cases eqI e.1 k
    · exact ih
    · rfl

theorem lookupK_some {α} (f : α → Val F) {m : List (Int × α)} {k : Int} {a : α} (l : Bool)
    (h : getA k m = some a) : lookupK (.int l k) (encM f m) = some (f a) := by
  rw [lookupK_enc, h]; rfl

theorem lookupK_none {α} (f : α → Val F) {m : List (Int × α)} {k : Int} (l : Bool)
    (h : getA k m = none) : lookupK (.int l k) (encM f m) = none := by
  rw [lookupK_enc, h]; rfl

theorem putK_enc {α} (f : α → Val F) (m : List (Int × α)) (k : Int) (v : α) :
    putK (.int true k) (f v) (encM f m) = encM f (putA k v m) := by
  rw [putK_eq]
  induction m with
  | nil => rfl
  | cons e m ih =>
    simp only [encM, List.map, Raw.putK, keyEq, putA] at ih ⊢
    cases eqI e.1 k
    · simp only [Bool.cond_false, List.map, ih]
    · rfl

theorem eqI_iff {a b : Int} : eqI a b = true ↔ a = b := by simp [eqI_eq]
theorem eqI_f {a b : Int} : eqI a b = false ↔ a ≠ b := by simp [eqI_eq]

theorem getA_none {α} {k : Int} {m : List (Int × α)} : getA k m = none ↔ k ∉ m.map (·.1) := by
  induction m with
  | nil => simp [getA]
  | cons e m ih =>
    simp only [getA, List.map, List.mem_cons, not_or]
    cases h : eqI e.1 k
    · have := eqI_f.1 h; simp [ih]; omega
    · have := eqI_iff.1 h; simp; omega

theorem getA_mem {α} {m : List (Int × α)} (hn : (m.map (·.1)).Nodup) {e : Int × α} (h : e ∈ m) :
    getA e.1 m = some e.2 := by
  induction m with
  | nil => cases h
  | cons x m ih =>
    simp only [List.map, List.nodup_cons] at hn
    rcases List.mem_cons.1 h with rfl | h
    · simp [getA, eqI_iff.2 rfl]
    · have : x.1 ≠ e.1 := fun he => hn.1 (he ▸ List.mem_map_of_mem h)
      simp [getA, eqI_f.2 this, ih hn.2 h]

theorem putA_keys {α} (k : Int) (v : α) (m : List (Int × α)) :
    (putA k v m).map (·.1) = if k ∈ m.map (·.1) then m.map (·.1) else m.map (·.1) ++ [k] := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    simp only [putA, List.map, List.mem_cons]
    cases h : eqI e.1 k
    · have : ¬ k = e.1 := fun he => eqI_f.1 h he.symm
      simp only [Bool.cond_false, List.map, ih, this, false_or]
      split <;> rfl
    · simp [eqI_iff.1 h]

theorem putA_nodup {α} {k : Int} {v : α} {m : List (Int × α)} (h : (m.map (·.1)).Nodup) :
    ((putA k v m).map (·.1)).Nodup := by
  rw [putA_keys]
  split
  · exact h
  · rename_i hk
    refine List.nodup_append.2 ⟨h, by simp, fun a ha b hb he => ?_⟩
    rw [List.mem_singleton] at hb
    exact hk (hb ▸ he ▸ ha)

theorem getA_putA {α} (k j : Int) (v : α) (m : List (Int × α)) :
    getA j (putA k v m) = if k = j then some v else getA j m := by
  induction m with
  | nil =>
    simp only [putA, getA]
    by_cases h : k = j
    · simp [h, eqI_iff.2 rfl]
    · simp [h, eqI_f.2 h]
  | cons e m ih =>
    simp only [putA]
    cases h : eqI e.1 k
    · simp only [Bool.cond_false, getA, ih]
      by_cases hk : k = j
      · have : e.1 ≠ j := hk ▸ eqI_f.1 h
        simp [hk, eqI_f.2 this]
      · simp [hk]
    · have he := eqI_iff.1 h
      simp only [Bool.cond_true, getA, he]
      by_cases hk : k = j
      · simp [hk, eqI_iff.2 rfl]
      · simp [hk, eqI_f.2 hk]

/-- `toMap` of pairs with distinct keys keeps them as they are. -/
theorem pairsOf_enc {α} (f : α → Val F) (m : List (Int × α)) {L}
    (hL : L = m.map fun e => .tup [.int true e.1, f e.2]) : pairsOf L = some (encM f m) := by
  rw [pairsOf_eq, hL]; clear hL
  induction m with
  | nil => rfl
  | cons e m ih => simp only [List.map, Raw.pairsOf, isKey, Bool.cond_true, ih]; rfl

theorem putA_new {α} {k : Int} {v : α} {m : List (Int × α)} (h : k ∉ m.map (·.1)) :
    putA k v m = m ++ [(k, v)] := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    simp only [List.map, List.mem_cons, not_or] at h
    simp [putA, eqI_f.2 (Ne.symm h.1), ih h.2]

theorem buildMap_enc {α} (f : α → Val F) (m : List (Int × α)) (h : (m.map (·.1)).Nodup) :
    buildMap (encM f m) = encM f m := by
  have key : ∀ (m : List (Int × α)) (s : List (Int × α)), ((s ++ m).map (·.1)).Nodup →
      (encM f m).foldl (fun m e => putK e.1 e.2 m) (encM f s) = encM f (s ++ m) := by
    intro m
    induction m with
    | nil => intro s _; simp [encM]
    | cons e m ih =>
      intro s hs
      have hk : e.1 ∉ s.map (·.1) := by
        simp only [List.map_append, List.map] at hs
        intro hm
        exact (List.nodup_append.1 hs).2.2 _ hm _ (.head _) rfl
      have := ih (s ++ [e]) (by simpa using hs)
      simp only [List.append_assoc, List.singleton_append] at this
      rw [← this]
      show List.foldl _ (putK (.int true e.1) (f e.2) (encM f s)) (encM f m) = _
      rw [putK_enc, putA_new hk]
  rw [buildMap_eq]
  exact key m [] (by simpa using h)

theorem perm_of_map {α β} {f : α → β} {l : List α} {L : List β} (h : L.Perm (l.map f)) :
    ∃ l' : List α, l'.Perm l ∧ L = l'.map f := by
  generalize hM : l.map f = M at h
  induction h generalizing l with
  | nil => exact ⟨[], by cases l <;> simp_all, rfl⟩
  | cons x _ ih =>
    cases l with
    | nil => cases hM
    | cons a l =>
      injection hM with h1 h2
      obtain ⟨l', hp, he⟩ := ih h2
      exact ⟨a :: l', hp.cons a, by simp [h1, he]⟩
  | swap x y t =>
    match l, hM with
    | a :: b :: l, hM =>
      injection hM with h1 h2; injection h2 with h2 h3
      exact ⟨b :: a :: l, .swap a b l, by simp [h1, h2, h3]⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨l2, p2, e2⟩ := ih2 hM
    obtain ⟨l1, p1, e1⟩ := ih1 e2.symm
    exact ⟨l1, p1.trans p2, e1⟩

end ScalaSource
