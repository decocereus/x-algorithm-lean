import HydrationProof.Model

/-! `checked_len`, `update_all` and what surrounds them in `trait Hydrator`, run from source. -/
namespace HydrationProof
open Bridge (Rs)
variable {Q C : Type}

/-! ## Positions -/

/-- What one answer does to one candidate. -/
def apply1 (upd : C → C → C) (c : C) : Option (Answer C) → C
  | some (.ok h) => upd c h
  | _ => c

/-- **Position by position.** Slot `i` of the result comes from slot `i` of the input and answer `i`. A slot
without an answer keeps its candidate, and an answer without a slot is dropped. -/
theorem settle_get (upd : C → C → C) (cs : List C) (rs : List (Answer C)) (i : Nat) :
    (settle upd cs rs)[i]? = cs[i]?.map fun c => apply1 upd c rs[i]? := by
  unfold settle
  induction cs generalizing rs i with
  | nil => cases rs <;> simp [Delivery.updateAll]
  | cons c cs ih =>
    cases rs with
    | nil => cases i <;> simp [Delivery.updateAll, apply1]
    | cons r rs => cases i with
      | zero => cases r <;> simp [Delivery.updateAll, apply1, Except.toOption]
      | succ i => simpa [Delivery.updateAll] using ih rs i

theorem settle_length (upd : C → C → C) (cs : List C) (rs : List (Answer C)) :
    (settle upd cs rs).length = cs.length := Delivery.updateAll_length ..

theorem settle_mismatch (upd : C → C → C) (cs : List C) (n : Nat) : settle upd cs (mismatch n) = cs := by
  apply List.ext_getElem?
  intro i
  rw [settle_get]
  cases cs[i]? <;> simp [mismatch, List.getElem?_replicate]
  split <;> rfl

theorem settle_take (upd : C → C → C) (cs : List C) (rs : List (Answer C)) (k : Nat) (hk : k < cs.length)
    (hr : k < rs.length) :
    settle upd cs (rs.take (k+1)) = (settle upd cs (rs.take k)).set k (apply1 upd cs[k] (some rs[k])) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_set, settle_get, settle_get, settle_length]
  by_cases h : k = i
  · subst h; simp [hk, hr]
  · simp only [h, ite_false]
    congr 1; funext c
    have : (i < k + 1) = (i < k) := by simp; omega
    simp [List.getElem?_take, this]

theorem settle_all (upd : C → C → C) (cs : List C) (rs : List (Answer C)) :
    settle upd cs (rs.take (min cs.length rs.length)) = settle upd cs rs := by
  apply List.ext_getElem?
  intro i
  rw [settle_get, settle_get]
  by_cases h : i < cs.length
  · by_cases h' : i < rs.length
    · simp [h', Nat.lt_min.mpr ⟨h, h'⟩, h]
    · simp [List.getElem?_take, h']
  · simp [List.getElem?_eq_none (Nat.le_of_not_lt h)]

/-! ## Loops -/

/-- A loop whose body finishes with `unit` each time and takes the states `st 0`, `st 1`, … -/
theorem forLoop_steps {f : Val Q C → St Q C → Res Q C (Val Q C)} {vs : List (Val Q C)} {s : St Q C}
    (st : Nat → St Q C) (n : Nat) (hn : vs.length = n) (h0 : s = st 0)
    (h : ∀ k (hk : k < vs.length), f vs[k] (st k) = .ok .unit (st (k+1)) ∨ f vs[k] (st k) = .cont (st (k+1))) :
    forLoop f vs s = .ok .unit (st n) := by
  subst hn h0
  induction vs generalizing st with
  | nil => rfl
  | cons v vs ih =>
    have := ih (fun k => st (k+1)) fun k hk => by
      have := h (k+1) (by simpa using hk)
      rwa [List.getElem_cons_succ] at this
    rcases h 0 (by simp) with h0 | h0 <;> rw [List.getElem_cons_zero] at h0 <;>
      simp only [forLoop, h0] <;> exact this

/-! ## The parsed functions -/

/-- **`checked_len`.** A list of the expected length is passed on. Any other becomes `expected` errors. -/
theorem checked_len_run (G : Ctx Q C) (rs : List (Answer C)) (n : Nat) (s : St Q C) :
    callFn G Src.checkedLen [answers rs, .nat n] s = .ok (answers (checked rs n)) s := by
  by_cases h : rs.length = n <;>
    simp [hyd, Src.checkedLen, answers, checked, mismatch, h, encA]

/-- **`update_all`**, the default method. The answers may have any length. -/
theorem update_all_run (G : Ctx Q C) (upd : C → C → C) (hG : G.meth "self" "update" = some fun _ => updateM upd)
    (i a : Nat) (cs : List C) (rs : List (Answer C)) (s : St Q C) (h : s.cells[a]? = some (cands cs)) :
    callFn G Src.updateAll [.obj "self" i, .ref a none, answers rs] s =
      .ok .unit (s.put a (settle upd cs rs)) := by
  have ha : a < s.cells.length := by
    rcases Nat.lt_or_ge a s.cells.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at h; cases h
  simp [hyd, Src.updateAll, h, cands, answers]
  rw [forLoop_steps (fun k => { cells := [cands (settle upd cs (rs.take k))], log := s.log })
    (min cs.length rs.length) (by simp) (by simp [cands, settle, Delivery.updateAll])]
  · simp [hyd, ha, settle_all, St.put, cands]
  · intro k hk
    left
    obtain ⟨h1, h2⟩ : k < cs.length ∧ k < rs.length := by simpa [Nat.lt_min] using hk
    have e : (settle upd cs (rs.take k))[k]? = some cs[k] := by
      rw [settle_get]; simp [h1, apply1, List.getElem?_take]
    obtain ⟨h', e'⟩ := List.getElem?_eq_some_iff.mp e
    rw [settle_take upd cs rs k h1 h2]
    cases hr : rs[k] with
    | ok x => simp [hyd, hr, encA, hG, updateM, cands, e', h1, settle_length, apply1]
    | error x =>
      have : (settle upd cs (rs.take k)).set k cs[k] = settle upd cs (rs.take k) := by
        rw [← e', List.set_getElem_self]
      simp [hyd, hr, encA, apply1, this]

end HydrationProof
