import DecisionProof.Named

/-!
# The order of a compiled list

`sort_by_key` by descending severity, on rows, is `Visibility.rank`.
-/
namespace DecisionProof
open TimelineProof (Val decodeRule)
open Visibility (Rule)
set_option autoImplicit false

def Row.key (r : Row) : Nat := r.2.2.action.kind.severity
def insertRow (r : Row) : List Row → List Row
  | [] => [r]
  | s :: t => if s.key ≤ r.key then r :: s :: t else s :: insertRow r t
def order (rows : List Row) : List Row := rows.foldr insertRow []

theorem insert_keyed (g : Row → Val) (r : Row) : (rows : List Row) →
    insertDesc r.key (g r) (rows.map fun r => (r.key, g r)) = (insertRow r rows).map fun r => (r.key, g r)
  | [] => rfl
  | s :: t => by
    simp only [List.map_cons, insertDesc, insertRow]
    split
    · rfl
    · simp only [List.map_cons, insert_keyed g r t]
theorem sort_keyed (g : Row → Val) : (rows : List Row) →
    (sortDesc (rows.map fun r => (r.key, g r))).map (·.2) = (order rows).map g := by
  intro rows
  have : sortDesc (rows.map fun r => (r.key, g r)) = (order rows).map fun r => (r.key, g r) := by
    induction rows with
    | nil => rfl
    | cons r t ih =>
      show insertDesc r.key (g r) (sortDesc _) = _
      rw [ih, insert_keyed]; rfl
  rw [this, List.map_map]; rfl

theorem mem_insert {r x : Row} : {rows : List Row} → x ∈ insertRow r rows ↔ x = r ∨ x ∈ rows
  | [] => by simp [insertRow]
  | s :: t => by
    simp only [insertRow]
    split
    · simp
    · simp only [List.mem_cons, mem_insert (rows := t)]
      constructor <;> rintro (h | h | h) <;> simp [h]
theorem mem_order {x : Row} : {rows : List Row} → (x ∈ order rows ↔ x ∈ rows)
  | [] => Iff.rfl
  | s :: t => by
    show x ∈ insertRow s (order t) ↔ _
    rw [mem_insert, mem_order (rows := t), List.mem_cons]

theorem insert_sorted {r : Row} : {rows : List Row} → rows.Pairwise (fun a b => b.key ≤ a.key) →
    (insertRow r rows).Pairwise fun a b => b.key ≤ a.key
  | [], _ => by simp [insertRow]
  | s :: t, h => by
    simp only [insertRow]
    have h' := List.pairwise_cons.1 h
    split
    · next k =>
      refine List.pairwise_cons.2 ⟨fun x m => ?_, h⟩
      rcases List.mem_cons.1 m with rfl | m
      · exact k
      · exact Nat.le_trans (h'.1 x m) k
    · next k =>
      refine List.pairwise_cons.2 ⟨fun x m => ?_, insert_sorted h'.2⟩
      rcases mem_insert.1 m with rfl | m
      · omega
      · exact h'.1 x m

theorem insert_filter (r : Row) (k : Visibility.ActionKind) : (rows : List Row) →
    (insertRow r rows).filter (·.2.2.action.kind == k) = (r :: rows).filter (·.2.2.action.kind == k)
  | [] => rfl
  | s :: t => by
    simp only [insertRow]
    split
    · rfl
    · next h =>
      have ih := insert_filter r k t
      simp only [List.filter_cons] at ih ⊢
      rw [ih]
      by_cases a : r.2.2.action.kind = k <;> by_cases b : s.2.2.action.kind = k <;> simp [a, b]
      exact absurd (by simp [Row.key, a, b]) h

/-- The compiled order of a list is its `rank`. -/
theorem order_rank (rows : List Row) : (order rows).map (·.2.2) = Visibility.rank (rows.map (·.2.2)) := by
  refine Visibility.rank_unique ?_ fun k => ?_
  · refine List.pairwise_map.2 ?_
    induction rows with
    | nil => exact .nil
    | cons r t ih => exact insert_sorted ih
  · have : (order rows).filter (·.2.2.action.kind == k) = rows.filter (·.2.2.action.kind == k) := by
      induction rows with
      | nil => rfl
      | cons r t ih =>
        show (insertRow r (order t)).filter _ = _
        rw [insert_filter, List.filter_cons, List.filter_cons, ih]
    have := congrArg (List.map (·.2.2)) this
    rw [List.filter_map, List.filter_map]; exact this
end DecisionProof
