import ContentReplyProof.Rank

/-! What content dedup does to the rows of the reply, one row and one column at a time. -/
namespace ContentReplyProof
open Bridge (Val FloatModel)
open Bridge.Machine (Totals)
open ScoringInputs (Sent)
open ReplyPathProof
open OutcomeProof (Row)
open ForYou.Scoring (Arith VmOut RankCand)
open ContentProof (cleared Above Stays Shares)
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {α : Type} [Arith α]

/-! ## 1. Columns -/

/-- The scores of the rows are the filled scores. -/
theorem rows_scores (vm : Option (VmOut α)) (cs : List (Sent α)) (l : List α) (h : cs.length = l.length) : (rowsOf vm cs l).map (·.score) = l := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map, row_at]
  by_cases lt : i < l.length
  · have a := List.getElem?_eq_getElem lt
    have b := List.getElem?_eq_getElem (show i < cs.length by omega)
    rw [a, b] <;> rfl
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt lt)]; cases cs[i]? <;> rfl

/-- The weighted scores of the rows are those of the value model. -/
theorem rows_weighted (v : VmOut α) (cs : List (Sent α)) (l : List α) (h : cs.length = l.length) (w : v.weighted.length = l.length) :
    (rowsOf (some v) cs l).map (·.weighted) = v.weighted.map some := by
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_map, row_at]
  by_cases lt : i < l.length
  · have a := List.getElem?_eq_getElem lt
    have b := List.getElem?_eq_getElem (show i < cs.length by omega)
    have c := List.getElem?_eq_getElem (show i < v.weighted.length by omega)
    rw [a, b]
    show some (v.weighted[i]?) = (v.weighted[i]?).map some
    rw [c] <;> rfl
  · rw [List.getElem?_eq_none (l := l) (Nat.le_of_not_lt lt), List.getElem?_eq_none (l := v.weighted) (by omega)]; cases cs[i]? <;> rfl

/-- What is in a row besides the score. -/
def rest (w : Row α) : Nat × Option α × List (Val α × Val α × Val α) := (w.id, w.weighted, w.heads)

/-- **It does not depend on the scores.** -/
theorem rows_rest (vm : Option (VmOut α)) (cs : List (Sent α)) (l l' : List α) (h : l.length = l'.length) : (rowsOf vm cs l).map rest = (rowsOf vm cs l').map rest := by
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_map, row_at]
  by_cases lt : i < l.length
  · have a := List.getElem?_eq_getElem lt
    have b := List.getElem?_eq_getElem (show i < l'.length by omega)
    rw [a, b]; cases cs[i]? <;> rfl
  · rw [List.getElem?_eq_none (l := l) (Nat.le_of_not_lt lt), List.getElem?_eq_none (l := l') (by omega)]

section
variable {fm : FloatModel α} {md5 : Bool} {vm : Option (VmOut α)} {r : Wire α}

theorem answer_scores (E : Even vm r.rows.length) : (answer fm md5 vm r).map (·.score) = filled fm (after' md5 vm r) :=
  rows_scores vm (posts r) _ (by rw [posts_length]; simp [filled, after_each E])
theorem answer_weighted {v : VmOut α} (E : Even (some v) r.rows.length) : (answer fm md5 (some v) r).map (·.weighted) = v.weighted.map some :=
  rows_weighted v (posts r) _ (by rw [posts_length]; simp [filled, after_each E]) (by rw [E.weighted v rfl]; simp [filled, after_each E])
theorem answer_rest (E : Even vm r.rows.length) : (answer fm md5 vm r).map rest = (undeduped fm vm r).map rest :=
  rows_rest vm (posts r) _ _ (by simp [filled, after_each E, before_each E])
theorem answer_each (E : Even vm r.rows.length) : OneEach (posts r) (answer fm md5 vm r) :=
  (one_each _ _ _).mpr (by rw [posts_length]; simp [filled, after_each E])

/-! ## 2. One row -/

/-- **Row `i` repeats a better one**: its score is finite, and a row above it, which keeps its own score, shares a key with it. -/
def Repeats (md5 : Bool) (cs : List (RankCand α)) (l : List (Option α)) (i : Nat) : Prop := ∃ x c j d, l[i]? = some (some x) ∧ Arith.fin x = true ∧ cs[i]? = some c ∧
  Above l j i ∧ Stays md5 cs l j ∧ cs[j]? = some d ∧ Shares md5 c d

/-- A repeat loses its score. Every other row has the score that it had, also if that was none. -/
theorem cleared_row (T : Totals fm) {cs : List (RankCand α)} {l : List (Option α)} {i : Nat} {s : Option α} {c : RankCand α} (hs : l[i]? = some s) (hc : cs[i]? = some c) :
    (Repeats md5 cs l i → (cleared md5 cs l)[i]? = some none) ∧ (¬Repeats md5 cs l i → (cleared md5 cs l)[i]? = some s) := by
  constructor
  · rintro ⟨x, c, j, d, hi, fx, hc, up, st, hd, sh⟩
    exact (ContentProof.greedy T md5 cs l hi fx hc).1.mpr ⟨j, d, up, st, hd, sh⟩
  · intro n
    cases s with
    | none =>
      rw [ContentProof.untouched md5 cs l i fun x h => by rw [hs] at h; cases h]; exact hs
    | some x =>
      cases fx : Arith.fin x with
      | false =>
        rw [ContentProof.untouched md5 cs l i fun y h => by rw [hs] at h; cases h; exact fx]; exact hs
      | true =>
        obtain ⟨a, b⟩ := ContentProof.greedy T md5 cs l hs fx hc
        refine b.resolve_left fun h => n ?_
        obtain ⟨j, d, up, st, hd, sh⟩ := a.mp h
        exact ⟨x, c, j, d, hs, fx, hc, up, st, hd, sh⟩

/-- Row `i` of the reply, from the score with index `i`. -/
theorem answer_at {i : Nat} {c : Line α} {y : Option α} (hc : r.rows[i]? = some c) (hy : (after' md5 vm r)[i]? = some y) :
    (answer fm md5 vm r)[i]? = some (rowAt' vm i (posted c) (y.getD (fm.lit 0 1))) := by
  have a : (posts r)[i]? = some (posted c) := by unfold posts; rw [List.getElem?_map, hc] <;> rfl
  have b : (filled fm (after' md5 vm r))[i]? = some (y.getD (fm.lit 0 1)) := by unfold filled; rw [List.getElem?_map, hy] <;> rfl
  unfold answer
  rw [row_at, a, b] <;> rfl

/-- **One row of the reply.** `s` is the score of post `i` before content dedup. -/
theorem row_is (T : Totals fm) {i : Nat} {c : Line α} {s : Option α} (hc : r.rows[i]? = some c) (hs : (before vm (posts r))[i]? = some s) :
    (Repeats md5 (keys r) (before vm (posts r)) i → (answer fm md5 vm r)[i]? = some (rowAt' vm i (posted c) (fm.lit 0 1))) ∧
      (¬Repeats md5 (keys r) (before vm (posts r)) i → (answer fm md5 vm r)[i]? = some (rowAt' vm i (posted c) (s.getD (fm.lit 0 1)))) := by
  have k : (keys r)[i]? = some c.rank := by unfold keys; rw [List.getElem?_map, hc] <;> rfl
  obtain ⟨a, b⟩ := cleared_row (fm := fm) (md5 := md5) T hs k
  exact ⟨fun h => answer_at hc (a h), fun h => answer_at hc (b h)⟩

/-- A missing score is above no row and below none, so that row takes and gives nothing. -/
theorem missing_is_out (cs : List (RankCand α)) (l : List (Option α)) {i : Nat} (h : l[i]? = some none) :
    ¬Repeats md5 cs l i ∧ ∀ j, ¬Above l i j ∧ ¬Above l j i := by
  refine ⟨?_, fun j => ⟨?_, ?_⟩⟩
  · rintro ⟨x, _, _, _, e, _⟩; rw [h] at e; cases e
  · rintro ⟨y, _, e, _⟩; rw [h] at e; cases e
  · rintro ⟨_, x, _, e, _⟩; rw [h] at e; cases e
end

end ContentReplyProof
