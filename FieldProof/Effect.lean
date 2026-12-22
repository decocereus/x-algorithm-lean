import FieldProof.Leaves

/-!
What each `update` does to a query, field by field, for any two queries.
-/
namespace FieldProof
open Bridge (Rs)
open ServerProof NetworkProof
variable {X : Type}

set_option maxRecDepth 100000 in
/-- **Every field after every `update`.** The fields and the ways are those that `writes` reads from the text. -/
theorem get_effect (type : String) (known : type ∈ NetworkProof.Src.updates.map (·.1)) (q h : Query X) {p : Path} (hp : p ∈ leaves) :
    get p (effect type q h) = merged (how type p) (get p q) (get p h) := by
  have all : leaves.map (fun p => get p (effect type q h)) = leaves.map fun p => merged (how type p) (get p q) (get p h) := by
    simp only [NetworkProof.Src.updates, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals computes
  exact List.map_inj_left.mp all p hp

end FieldProof
