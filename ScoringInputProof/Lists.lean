import ScoringInputProof.Leaves

/-! Inductions over the list functions and loops of the evaluator. -/
namespace ScoringInputs
open Bridge (Val)
set_option autoImplicit false
variable {F A : Type}

/-- `map` with a closure that also changes variables. `P n s` says that the variables
in `s` can take `n` more rounds. -/
theorem mapF_inv {f : Fun F} {e g : A → Val F} {P : Nat → Env F → Prop}
    (step : ∀ n s a, P (n + 1) s → ∃ s', f [e a] s = .ok (g a) s' ∧ P n s') :
    ∀ (l : List A) (n : Nat) (s : Env F), P (l.length + n) s →
      ∃ s', mapF f (l.map e) s = .ok (l.map g) s' ∧ P n s'
  | [], n, s, h => ⟨s, rfl, by simpa using h⟩
  | a :: l, n, s, h => by
    obtain ⟨s', q, h⟩ := step (l.length + n) s a (by simpa [Nat.add_right_comm] using h)
    obtain ⟨s'', r, h⟩ := mapF_inv step l n s' h
    exact ⟨s'', by simp [mapF, q, r, Res.bind], h⟩

theorem mapF_pure {f : Fun F} {e g : A → Val F} {s : Env F} (step : ∀ a, f [e a] s = .ok (g a) s) (l : List A) :
    mapF f (l.map e) s = .ok (l.map g) s := by
  induction l with
  | nil => rfl
  | cons a l h => simp [mapF, step, h, Res.bind]

theorem filterF_pure {f : Fun F} {e : A → Val F} {p : A → Bool} {s : Env F}
    (step : ∀ a, f [e a] s = .ok (.bool (p a)) s) (l : List A) :
    filterF f (l.map e) s = .ok ((l.filter p).map e) s := by
  induction l with
  | nil => rfl
  | cons a l h => cases q : p a <;> simp [filterF, step, h, Res.bind, asBool, q]

theorem filterMapF_pure {B : Type} {f : Fun F} {e : A → Val F} {k : B → Val F} {g : A → Option B} {s : Env F}
    (step : ∀ a, f [e a] s = .ok (Bridge.optV k (g a)) s) (l : List A) :
    filterMapF f (l.map e) s = .ok ((l.filterMap g).map k) s := by
  induction l with
  | nil => rfl
  | cons a l h => cases q : g a <;> simp [filterMapF, step, h, Res.bind, Bridge.optV, q]

/-- `fold` with an accumulator that can take a limited number of rounds. -/
theorem foldF_inv {B : Type} {f : Fun F} {e : A → Val F} {k : B → Val F} {g : B → A → B} {P : Nat → B → Prop} {s : Env F}
    (step : ∀ n b a, P (n + 1) b → f [k b, e a] s = .ok (k (g b a)) s ∧ P n (g b a)) :
    ∀ (l : List A) (n : Nat) (b : B), P (l.length + n) b →
      foldF f (k b) (l.map e) s = .ok (k (l.foldl g b)) s ∧ P n (l.foldl g b)
  | [], n, b, h => ⟨rfl, by simpa using h⟩
  | a :: l, n, b, h => by
    obtain ⟨q, h⟩ := step (l.length + n) b a (by simpa [Nat.add_right_comm] using h)
    obtain ⟨r, h⟩ := foldF_inv step l n _ h
    exact ⟨by simp [foldF, q, r, Res.bind], h⟩

theorem allF_pure {f : Fun F} {e : A → Val F} {p : A → Bool} {s : Env F}
    (step : ∀ a, f [e a] s = .ok (.bool (p a)) s) (l : List A) :
    allF f (l.map e) s = .ok (.bool (l.all p)) s := by
  induction l with
  | nil => rfl
  | cons a l h => cases q : p a <;> simp [allF, step, h, Res.bind, asBool, q]

/-- A loop over a `&mut` slice. -/
theorem loopW_inv {f : Val F → Env F → Res F (Val F)} {e g : A → Val F} {P : Nat → Env F → Prop}
    (step : ∀ n s a, P (n + 1) s → ∃ s', f (e a) s = .ok (g a) s' ∧ P n s') :
    ∀ (l : List A) (n : Nat) (s : Env F), P (l.length + n) s →
      ∃ s', loopW f (l.map e) s = .ok (l.map g) s' ∧ P n s'
  | [], n, s, h => ⟨s, rfl, by simpa using h⟩
  | a :: l, n, s, h => by
    obtain ⟨s', q, h⟩ := step (l.length + n) s a (by simpa [Nat.add_right_comm] using h)
    obtain ⟨s'', r, h⟩ := loopW_inv step l n s' h
    exact ⟨s'', by simp [loopW, q, r, Res.bind], h⟩

theorem loopW_pure {f : Val F → Env F → Res F (Val F)} {e g : A → Val F} {s : Env F}
    (step : ∀ a, f (e a) s = .ok (g a) s) (l : List A) : loopW f (l.map e) s = .ok (l.map g) s := by
  induction l with
  | nil => rfl
  | cons a l h => simp [loopW, step, h, Res.bind]

end ScoringInputs
