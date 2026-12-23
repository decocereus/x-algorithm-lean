import PageProof.Context

/-!
Plackett–Luce sampling as a function of the draws, without its text. Places are positions in the list of logits.

Nothing here needs a law of arithmetic. Whatever `exp`, rounding and the draws do, each round takes one of the places that are left.
-/
namespace PageProof
open Bridge
variable {F : Type}

/-- The largest logit that is left. -/
def topLogit (fm : FloatModel F) (logits : List F) (rem : List Nat) : F :=
  (rem.map fun i => logits[i]?.getD fm.negInf).foldl fm.max fm.negInf

/-- One weight for every place that is left. -/
def weights (W : World F) (logits : List F) (rem : List Nat) : List F :=
  rem.map fun i => W.exp (W.fm.sub (logits[i]?.getD W.fm.negInf) (topLogit W.fm logits rem))

def total (fm : FloatModel F) (ws : List F) : F := ws.foldl fm.add fm.sum0

/-- Take weights off the draw until it is `<= 0.0`. The result is what is left of the draw and the place of the last weight taken, or
`last` if the draw stays above zero. -/
def spend (fm : FloatModel F) (last : Nat) : List F → Nat → F → F × Nat
  | [], _, x => (x, last)
  | w :: ws, j, x => if fm.le (fm.sub x w) (fm.lit 0 1) then (fm.sub x w, j) else spend fm last ws (j + 1) (fm.sub x w)

/-- Which of the places that are left draw `n` takes. -/
def chosen (W : World F) (logits : List F) (n : Nat) (rem : List Nat) : Nat :=
  let ws := weights W logits rem
  (spend W.fm (rem.length - 1) ws 0 (W.fm.mul (W.draw n) (total W.fm ws))).2

/-- The probability that is recorded for it. -/
def probOf (W : World F) (logits : List F) (n : Nat) (rem : List Nat) : F :=
  let ws := weights W logits rem
  W.fm.div (ws[chosen W logits n rem]?.getD W.fm.negInf) (total W.fm ws)

/-- The places in the order in which they are drawn, with their probabilities. `n` counts the draws before. -/
def sampled (W : World F) (logits : List F) : Nat → Nat → List Nat → List (Nat × F)
  | 0, _, _ => []
  | k + 1, n, rem => match rem with
    | [] => []
    | _ => (rem[chosen W logits n rem]?.getD 0, probOf W logits n rem) ::
        sampled W logits k (n + 1) (rem.eraseIdx (chosen W logits n rem))

/-- All places are drawn. -/
def drawAll (W : World F) (logits : List F) : List (Nat × F) := sampled W logits logits.length 0 (List.range logits.length)

theorem spend_lt (fm : FloatModel F) {last m : Nat} (hl : last < m) (ws : List F) (j : Nat) (x : F) (h : j + ws.length ≤ m) :
    (spend fm last ws j x).2 < m := by
  induction ws generalizing j x with
  | nil => exact hl
  | cons w ws ih =>
    simp only [List.length_cons] at h
    simp only [spend]
    split
    · show j < m; omega
    · exact ih _ _ (by omega)

theorem chosen_lt (W : World F) (logits : List F) (n : Nat) {rem : List Nat} (h : rem ≠ []) : chosen W logits n rem < rem.length := by
  have := List.length_pos_iff.mpr h
  exact spend_lt _ (by omega) _ _ _ (by simp [weights])

theorem sampled_perm (W : World F) (logits : List F) (k n : Nat) (rem : List Nat) (h : rem.length ≤ k) :
    ((sampled W logits k n rem).map (·.1)).Perm rem := by
  induction k generalizing n rem with
  | zero => have : rem = [] := List.length_eq_zero_iff.mp (by omega); subst this; exact .refl _
  | succ k ih =>
    cases rem with
    | nil => exact .refl _
    | cons r rem =>
      have hc := chosen_lt W logits n (rem := r :: rem) (by simp)
      simp only [sampled, List.map_cons]
      refine ((ih _ _ ?_).cons _).trans ?_
      · rw [List.length_eraseIdx_of_lt hc]; simp at h ⊢; omega
      · rw [List.getElem?_eq_getElem hc]
        rw [List.eraseIdx_eq_take_drop_succ]
        conv => rhs; rw [← List.take_append_drop (chosen W logits n (r :: rem)) (r :: rem), List.drop_eq_getElem_cons hc]
        exact List.perm_middle.symm

/-- **Every outcome of the draws is a permutation of the places.** -/
theorem drawAll_perm (W : World F) (logits : List F) : ((drawAll W logits).map (·.1)).Perm (List.range logits.length) :=
  sampled_perm _ _ _ _ _ (by simp)

theorem drawAll_length (W : World F) (logits : List F) : (drawAll W logits).length = logits.length := by
  simpa using (drawAll_perm W logits).length_eq

end PageProof
