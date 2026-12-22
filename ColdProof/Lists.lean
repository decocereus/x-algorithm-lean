import ColdProof.Leaves

/-! Closures over whole lists: `map` and `filter` with effects, stable sorting, `max_by`. -/
namespace ColdProof
open Bridge (Val FloatModel)
set_option linter.unusedSimpArgs false
variable {F : Type}

/-! ### One effect for each element

`g` gives what each element got from outside. `key` tells elements apart. -/

/-- Two functions, one for the element with key `k` and one for the others. -/
private theorem patch {β A} (key : β → Nat) (v : β) (l : List β) (hn : ((v :: l).map key).Nodup) (a : A) (g : Nat → A) :
    ∃ g' : Nat → A, g' (key v) = a ∧ ∀ w ∈ l, g' (key w) = g (key w) := by
  refine ⟨fun k => if k = key v then a else g k, by simp, fun w hw => ?_⟩
  simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
  simp [hn.1 w hw]

theorem filter_run {β A} [Inhabited A] (key : β → Nat) (f : Fun F) (e : β → Val F) (p : β → A → Bool)
    (R : β → A → Prop) (s : Env F) (l : List β) (hn : (l.map key).Nodup)
    (step : ∀ v ∈ l, ∀ t, ∃ a t', R v a ∧ f [e v] s t = .ok (.bool (p v a)) s t') (t : Nat) :
    ∃ (g : Nat → A) (t' : Nat), (∀ v ∈ l, R v (g (key v))) ∧
      filterF f (l.map e) s t = .ok ((l.filter fun v => p v (g (key v))).map e) s t' := by
  induction l generalizing t with
  | nil => exact ⟨fun _ => default, t, by simp, rfl⟩
  | cons v l ih =>
    obtain ⟨a, t1, ra, h1⟩ := step v (by simp) t
    obtain ⟨g, t2, rg, h2⟩ := ih (by simp at hn; exact hn.2) (fun w hw => step w (by simp [hw])) t1
    obtain ⟨g', ga, gs⟩ := patch key v l hn a g
    refine ⟨g', t2, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · rw [ga]; exact ra
      · rw [gs w hw]; exact rg w hw
    · have c : l.filter (fun v => p v (g' (key v))) = l.filter fun v => p v (g (key v)) :=
        List.filter_congr fun w hw => by rw [gs w hw]
      simp only [List.map_cons, filterF, h1, cold, h2, List.filter_cons, ga, c]
      cases p v a <;> simp

theorem map_run {β A} [Inhabited A] (key : β → Nat) (f : Fun F) (e : β → Val F) (r : β → A → Val F)
    (R : β → A → Prop) (s : Env F) (l : List β) (hn : (l.map key).Nodup)
    (step : ∀ v ∈ l, ∀ t, ∃ a t', R v a ∧ f [e v] s t = .ok (r v a) s t') (t : Nat) :
    ∃ (g : Nat → A) (t' : Nat), (∀ v ∈ l, R v (g (key v))) ∧
      mapF f (l.map e) s t = .ok (l.map fun v => r v (g (key v))) s t' := by
  induction l generalizing t with
  | nil => exact ⟨fun _ => default, t, by simp, rfl⟩
  | cons v l ih =>
    obtain ⟨a, t1, ra, h1⟩ := step v (by simp) t
    obtain ⟨g, t2, rg, h2⟩ := ih (by simp at hn; exact hn.2) (fun w hw => step w (by simp [hw])) t1
    obtain ⟨g', ga, gs⟩ := patch key v l hn a g
    refine ⟨g', t2, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · rw [ga]; exact ra
      · rw [gs w hw]; exact rg w hw
    · have c : l.map (fun v => r v (g' (key v))) = l.map fun v => r v (g (key v)) :=
        List.map_congr_left fun w hw => by rw [gs w hw]
      simp [mapF, h1, cold, h2, ga, c]

/-- `filter_run` and `map_run` about a named result. -/
theorem filter_eq {β A} [Inhabited A] {f : Fun F} {e : β → Val F} {l : List β} {s : Env F} {t : Nat} {m}
    (hm : filterF f (l.map e) s t = m) (key : β → Nat) (p : β → A → Bool) (R : β → A → Prop) (hn : (l.map key).Nodup)
    (step : ∀ v ∈ l, ∀ t, ∃ a t', R v a ∧ f [e v] s t = .ok (.bool (p v a)) s t') :
    ∃ (g : Nat → A) (t' : Nat), (∀ v ∈ l, R v (g (key v))) ∧
      m = .ok ((l.filter fun v => p v (g (key v))).map e) s t' := hm ▸ filter_run key f e p R s l hn step t
theorem map_eq {β A} [Inhabited A] {f : Fun F} {e : β → Val F} {l : List β} {s : Env F} {t : Nat} {m}
    (hm : mapF f (l.map e) s t = m) (key : β → Nat) (r : β → A → Val F) (R : β → A → Prop) (hn : (l.map key).Nodup)
    (step : ∀ v ∈ l, ∀ t, ∃ a t', R v a ∧ f [e v] s t = .ok (r v a) s t') :
    ∃ (g : Nat → A) (t' : Nat), (∀ v ∈ l, R v (g (key v))) ∧
      m = .ok (l.map fun v => r v (g (key v))) s t' := hm ▸ map_run key f e r R s l hn step t

/-- `map` and `filter` with closures that have no effect. -/
theorem map_pure {β} (f : Fun F) (e r : β → Val F) (s : Env F) (t : Nat) (l : List β)
    (h : ∀ v ∈ l, f [e v] s t = .ok (r v) s t) : mapF f (l.map e) s t = .ok (l.map r) s t := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [mapF, h v (by simp), cold, ih fun w hw => h w (by simp [hw])]

theorem filter_pure {β} (f : Fun F) (e : β → Val F) (p : β → Bool) (s : Env F) (t : Nat) (l : List β)
    (h : ∀ v ∈ l, f [e v] s t = .ok (.bool (p v)) s t) :
    filterF f (l.map e) s t = .ok ((l.filter p).map e) s t := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    cases k : p v <;> simp [filterF, h v (by simp), k, cold, ih fun w hw => h w (by simp [hw])]

/-! ### Sorting -/

/-- `total_cmp` is a total preorder on every value, NaN included. -/
structure Total (fm : FloatModel F) : Prop where
  swap : ∀ a b, fm.total b a = (fm.total a b).swap
  trans : ∀ a b c, fm.total a b ≠ .gt → fm.total b c ≠ .gt → fm.total a c ≠ .gt

/-- A comparison that `sort_by` accepts. -/
structure Preorder' {β} (r : β → β → Ordering) : Prop where
  swap : ∀ a b, r b a = (r a b).swap
  trans : ∀ a b c, r a b ≠ .gt → r b c ≠ .gt → r a c ≠ .gt

theorem Total.pre {fm : FloatModel F} (h : Total fm) : Preorder' fm.total := ⟨h.swap, h.trans⟩

theorem toOrd_ordV (o : Ordering) : Bridge.toOrd (Bridge.ordV o : Val F) = some o := by
  cases o <;> simp [Bridge.toOrd, Bridge.ordV]

theorem Preorder'.flip {β} {r : β → β → Ordering} (h : Preorder' r) : Preorder' fun a b => r b a :=
  ⟨fun a b => h.swap b a, fun a b c x y => h.trans c b a y x⟩

theorem Preorder'.comap {β γ} {r : β → β → Ordering} (h : Preorder' r) (g : γ → β) : Preorder' fun a b => r (g a) (g b) :=
  ⟨fun _ _ => h.swap _ _, fun _ _ _ => h.trans _ _ _⟩

/-- Lexicographic order. -/
theorem Preorder'.then {β} {r q : β → β → Ordering} (h : Preorder' r) (k : Preorder' q) :
    Preorder' fun a b => (r a b).then (q a b) := by
  refine ⟨fun a b => ?_, fun a b c x y => ?_⟩
  · simp only [h.swap a b, k.swap a b]
    cases r a b <;> rfl
  · have t1 := h.trans a b c
    have t2 := h.trans c a b
    have t3 := h.trans b c a
    have t4 := k.trans a b c
    simp only [h.swap a c, h.swap a b, h.swap b c] at t2 t3
    revert x y t1 t2 t3 t4
    cases r a b <;> cases r b c <;> cases r a c <;>
      simp [Ordering.then, Ordering.swap]
    exact fun x y h => h x y

theorem nat_pre : Preorder' fun a b : Nat => compare a b :=
  ⟨fun a b => (Nat.compare_swap a b).symm, fun a b c => by
    simp only [ne_eq, Nat.compare_eq_gt]; omega⟩

/-- `sort_by` on encoded values is a stable merge sort of what they encode. -/
theorem sortV_enc {β} (e : β → Val F) (r : β → β → Ordering) (c : Val F → Val F → Option Ordering) (l : List β)
    (h : ∀ a ∈ l, ∀ b ∈ l, c (e a) (e b) = some (r a b)) (o : Preorder' r) :
    Bridge.sortV c (l.map e) = some ((l.mergeSort fun a b => r a b != .gt).map e) := by
  have t : Bridge.totalOn c (l.map e) = true := by
    simp only [Bridge.totalOn, Bool.and_eq_true, List.all_map, List.all_eq_true, Function.comp]
    refine ⟨fun a ha b hb => ?_, fun a ha b hb d hd => ?_⟩
    · simp [h a ha b hb, h b hb a ha, o.swap a b]
    · rw [h a ha b hb, h b hb d hd, h a ha d hd]
      have := o.trans a b d
      cases x : r a b <;> cases y : r b d <;> cases z : r a d <;> simp_all
  unfold Bridge.sortV
  rw [ite_eq_left t]
  refine congrArg some ?_
  rw [List.map_mergeSort (s := fun a b => c a b != some .gt)]
  intro a ha b hb
  rw [h a ha b hb]; cases r a b <;> rfl

/-- `max_by` on encoded values. -/
theorem maxBy_enc {β} (e : β → Val F) (r : β → β → Ordering) (c : Val F → Val F → Option Ordering) (l : List β) (a : β)
    (h : ∀ x ∈ a :: l, ∀ y ∈ a :: l, c (e x) (e y) = some (r x y)) :
    maxBy c (e a) (l.map e) = some (e (l.foldl (fun a b => if r a b = .gt then a else b) a)) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    have ha := ih a fun x hx y hy => h x (by simp at hx ⊢; grind) y (by simp at hy ⊢; grind)
    have hb := ih b fun x hx y hy => h x (by simp at hx ⊢; grind) y (by simp at hy ⊢; grind)
    cases k : r a b <;> simp [maxBy, h a (by simp) b (by simp), k, ha, hb]

/-- A chosen element is one of those given, and none is strictly better. -/
theorem fold_max {β} {r : β → β → Ordering} (o : Preorder' r) (l : List β) (a : β) :
    let m := l.foldl (fun a b => if r a b = .gt then a else b) a
    m ∈ a :: l ∧ ∀ x ∈ a :: l, r x m ≠ .gt := by
  have refl : ∀ x, r x x ≠ .gt := fun x h => by have := o.swap x x; rw [h] at this; cases this
  induction l generalizing a with
  | nil => simpa using refl a
  | cons b l ih =>
    simp only [List.foldl_cons]
    obtain ⟨m1, m2⟩ := ih (if r a b = .gt then a else b)
    refine ⟨?_, ?_⟩
    · rcases List.mem_cons.mp m1 with h | h
      · rw [h]; split <;> simp
      · simp [h]
    · have hd := m2 (if r a b = .gt then a else b) (by simp)
      intro x hx
      by_cases g : r a b = .gt
      · simp only [g, ite_true] at m2 hd ⊢
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hd
        rcases List.mem_cons.mp hx with rfl | hx
        · refine o.trans _ a _ ?_ hd
          rw [o.swap a x, g]; decide
        · exact m2 x (by simp [hx])
      · simp only [g, ite_false] at m2 hd ⊢
        rcases List.mem_cons.mp hx with rfl | hx
        · exact o.trans _ b _ g hd
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hd
        · exact m2 x (by simp [hx])
end ColdProof
