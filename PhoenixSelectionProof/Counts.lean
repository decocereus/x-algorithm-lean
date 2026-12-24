import PhoenixSelectionProof.Cases

/-! The numbers of the made-up requests. Nothing here runs the pipeline. -/
namespace PhoenixSelectionProof.Examples
open LateSelectionProof.Examples (upTo hidden)

theorem distinct_counts : distinct.rows.length = 51 ∧ (distinct.rows.map Row.id).Nodup ∧ (distinct.rows.map fun r => r.repost.getD r.id).Nodup ∧
    hidden.length = 19 ∧ (upTo 1 50 hidden).length = 31 ∧ 51 ∈ distinct.rows.map Row.id ∧ 51 ∉ upTo 1 50 hidden ∧ 51 ∉ hidden := by decide +kernel
theorem copies_counts : copies.rows.length = 7 ∧ ¬(copies.rows.map Row.id).Nodup ∧ ¬(copies.rows.map fun r => r.repost.getD r.id).Nodup := by decide +kernel
/-- Fewer than the loops of these requests have room for. -/
theorem small : copies.rows.length < 999 ∧ distinct.rows.length < 999 := by decide +kernel
end PhoenixSelectionProof.Examples
