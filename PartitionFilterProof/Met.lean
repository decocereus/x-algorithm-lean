import PartitionFilterProof.Wired
import EarlySelectionProof.Met

/-!
The assumptions of `PartitionFilters.request_to_scorers` hold for the made-up requests of `EarlySelectionProof`, and the kernel runs them through the whole parsed pipeline.
`AuthorSocialgraphFilter` is on in them. In `EarlySelectionProof.Examples` it is a definition in Lean. Here it is its own text, in a world that rejects the posts of muted authors.
-/
namespace PartitionFilterProof.Met
open Bridge
open EarlySelectionProof (earlyLeaves)
open EarlySelectionProof.Examples
open FiveProof (Components History Outer)
open WiringProof (Built phoenix Conditioned)
set_option linter.unusedVariables false

section
variable (c : Case)

/-- Every condition is false, nothing panics, and a partition rejects the posts of muted authors. -/
def world : Worlds Float := fun _ _ _ _ _ => ⟨false, fun _ v => !c.mutes v, none⟩
def rest : Components Float := partitionLeaves passing (world c) (others c)
def live : Components Float := c.outer.live ⟨false, false⟩ (fun _ => {}) (earlyLeaves c.outer.fm passing (rest c))

/-- Which components are on does not depend on how filters run. -/
theorem conditioned_with (run : Built → AttachProof.Query Float → List V → String → FiveProof.Run Float (List V × List V)) :
    Conditioned (on c) (c.outer.live ⟨false, false⟩ (fun _ => {}) (earlyLeaves c.outer.fm passing (withRun (others c) run))) (fetches c) (query c) (part c) where
  filterOn := (conditioned c).filterOn
  scorerOn := (conditioned c).scorerOn
  selectorOn := (conditioned c).selectorOn
  sourceOn := (conditioned c).sourceOn
  queryOn := (conditioned c).queryOn
  partOn := (conditioned c).partOn
theorem conditioned_live : Conditioned (on c) (live c) (fetches c) (query c) (part c) := conditioned_with c (partitionRun passing (world c) (others c))

/-- The parsed `execute_stages` on the request of the case. -/
def ran := StageProof.run (RunnerProof.composed (phoenix.leaves (fun _ _ => true) (live c)) (phoenix.fetches (fetches c)) (crew c)) StageProof.Src.executeStages [.self, .query c.query] []
/-- The posts that the pipeline's result has, and those that its filters removed. -/
def through : Option (List Nat × List Nat) := match ran c with
  | .ok (.struct _ fs, _) _ => match assoc "selected_candidates" fs, assoc "filtered_candidates" fs with
    | some (.cands a), some (.cands b) => some (a.map idOf, b.map idOf)
    | _, _ => none
  | _ => none
theorem through_ok {r : List Nat × List Nat} (h : through c = some r) : ∃ v outs t, ran c = .ok (v, outs) t := by
  unfold through at h
  split at h
  · rename_i e; exact ⟨_, _, _, e⟩
  · cases h
end

/-- **The kernel runs the pipeline.** Four filters are on: the three of `EarlySelectionProof` and `AuthorSocialgraphFilter`. Each is answered by its text. For the last one `world` says which posts
are rejected. That is not computed from its question. The results are those of `EarlySelectionProof.Examples.small_requests`. -/
theorem requests : through copies = some ([2, 1], [1, 30]) ∧ through muted = some ([], [2, 40]) ∧ through { muted with rows := muted.rows.reverse } = some ([2], [40]) := by decide +kernel
end PartitionFilterProof.Met
