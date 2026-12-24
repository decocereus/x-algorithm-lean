import Bridge.Stateful

/-! Lemmas that the filter proofs of this directory share. `Bridge` has the same facts for `usize`. -/
namespace FilterMissing
open Bridge
variable {F : Type}

def u32V (n : Nat) : Val F := .int .u32 n

@[rust] theorem rd_u32 (fm : FloatModel F) (s : Env F) (n : Nat) : rd fm s (u32V n) = .some (u32V n) := rfl
@[rust] theorem isRef_u32 (n : Nat) : isRef (u32V n : Val F) = false := rfl
@[rust] theorem coerce_u32 (t : Rs) (n : Nat) : coerce t (u32V n : Val F) = u32V n := by
  induction t with
  | ty => rfl
  | addr t ih => exact ih
  | _ => rfl

theorem hi_u64 : IntTy.u64.hi = ((2 ^ 64 : Nat) : Int) := by simp [IntTy.hi]

theorem cast_u32 (fm : FloatModel F) (n : Nat) (h : n < 2 ^ 64) : castV fm "u64" (u32V n) = .some (u64 n) := by
  have := wrap_nat .u64 n (2 ^ 64) rfl hi_u64 h
  simp [castV, u32V, intTyOf, this, u64]

@[rust] theorem lt_u64 (fm : FloatModel F) (s : Env F) (a b : Nat) : arithL fm "<" (u64 a) (u64 b) s = .ok (.bool (decide (a < b))) s := by
  rw [u64, u64, arithL_nat _ _ _ _ _ _ _ (by simp)]; simp [arith, unify]

/-- `forLoop_inv'` for an environment that is `st t` only up to unfolding. -/
theorem forLoop_from {α σ} (f : Val F → Env F → Res F (Val F)) (e : α → Val F) (st : σ → Env F) (step : σ → α → σ) (Inv : σ → List α → Prop)
    (l : List α) (t : σ) (E : Env F) (hE : E = st t)
    (h : ∀ t a l, Inv t (a :: l) → ((∃ v, f (e a) (st t) = .ok v (st (step t a))) ∨ f (e a) (st t) = .cont (st (step t a))) ∧ Inv (step t a) l)
    (hi : Inv t l) : forLoop f (l.map e) E = .ok .unit (st (l.foldl step t)) := by
  subst hE
  exact forLoop_inv' f e st step Inv h l t hi

/-- A loop that returns at the first element with `p` and otherwise changes nothing. -/
theorem forLoop_find {α} (f : Val F → Env F → Res F (Val F)) (e : α → Val F) (p : α → Bool) (r : α → Val F) (s : Env F) (l : List α)
    (h : ∀ a ∈ l, f (e a) s = if p a then .ret (r a) s else .ok .unit s) :
    forLoop f (l.map e) s = match l.find? p with | .some a => .ret (r a) s | .none => .ok .unit s := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h1 := h a (by simp)
    have ih := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    cases hp : p a with
    | true =>
      rw [hp, ite_eq_left rfl] at h1
      simp only [List.map_cons, forLoop, h1, List.find?_cons, hp]
    | false =>
      rw [hp, ite_eq_right (by simp)] at h1
      simp only [List.map_cons, forLoop, h1, List.find?_cons, hp]
      exact ih

/-- A post keeps its place in both lists of `keeps`. -/
theorem keeps_congr {p q : Cand F → Bool} {cs : List (Cand F)} (h : ∀ c ∈ cs, p c = q c) : (keeps p cs : Val F) = keeps q cs := by
  have a : cs.filter p = cs.filter q := List.filter_congr h
  have b : (cs.filter fun c => !p c) = cs.filter fun c => !q c := List.filter_congr fun c hc => by rw [h c hc]
  simp only [keeps, a, b]

end FilterMissing
