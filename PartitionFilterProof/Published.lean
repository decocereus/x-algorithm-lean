import PartitionFilterProof.Source
import PartitionFilterProof.Thin
import WiringProof.Published

/-!
The 19 published texts.

The names are not a list that somebody typed. The reader takes each one from its `impl` line, and the kernel compares them with the names in the parsed constructor of
`PhoenixCandidatePipeline`.
-/
set_option maxRecDepth 100000
namespace PartitionFilterProof
open WiringProof (Built phoenix)
set_option linter.unusedVariables false

/-- The three filters that `EarlySelectionProof` runs from their own texts. -/
def three : List String := ["DropDuplicatesFilter", "OONRetweetReplyFilter", "RetweetDeduplicationFilter"]

/-- What the reader makes of the texts. -/
@[irreducible] def readAll : List Read := Src.published.filterMap readImpl

/-- **Every text is read.** -/
theorem read_count : Src.published.length = 19 ∧ readAll.length = 19 := by decide +kernel
/-- **They are the filters of the constructor**, in its order, without the three. -/
theorem read_names : readAll.map (·.name) = (phoenix.filters.map (·.type)).filter (fun t => decide (t ∉ three)) := by decide +kernel
/-- **Each of them only leaves posts out.** The kernel runs the reader and the analysis. -/
theorem all_thin : readAll.all Read.thin = true := by decide +kernel

/-- The text for a type name, as read. -/
def readOf (t : String) : Option Read := readAll.find? fun r => r.name == t

/-- **A listed filter is one of the three, or it has a text that only leaves posts out.** -/
theorem listed_thin (k : Built) (m : k ∈ phoenix.filters) (n : k.type ∉ three) : ∃ r, readOf k.type = some r ∧ r.name = k.type ∧ r.thin = true := by
  have a : k.type ∈ readAll.map (·.name) := by
    rw [read_names]
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨k, m, rfl⟩, decide_eq_true n⟩
  obtain ⟨r₀, m₀, e₀⟩ := List.mem_map.mp a
  have e₀ : r₀.name = k.type := e₀
  cases f : readAll.find? (fun r => r.name == k.type) with
  | none => exact absurd (show (r₀.name == k.type) = true from beq_iff_eq.mpr e₀) (List.find?_eq_none.mp f r₀ m₀)
  | some r =>
    have p := List.find?_some (p := fun r : Read => r.name == k.type) f
    exact ⟨r, f, beq_iff_eq.mp p, List.all_eq_true.mp all_thin r (List.mem_of_find?_eq_some f)⟩

/-! ## Runs -/

/-- Every condition is `b`, every partition keeps the posts at even places, and nothing panics. -/
def steady (b : Bool) : World Nat := fun _ => ⟨b, fun i _ => i % 2 == 0, none⟩
def row : List Nat := [0, 1, 2, 3, 4, 5]
def halves : List Nat × List Nat := ([0, 2, 4], [1, 3, 5])

/-- **The meaning is not empty.** All 19 come back with two lists. If each condition is false, 18 split their posts and `TopicIdsFilter` gives them all back. -/
theorem runs_false : readAll.all (fun r => decide ((r.exec (steady false) row).lists = some (if r.name = "TopicIdsFilter" then (row, []) else halves))) = true := by decide +kernel
/-- If each condition is true, three give all posts back at once. `TopicIdsFilter` splits twice, and **its removed posts are then not in the order of the input**. The kept ones are.
This is a run of the `Code` in a made-up world. The numbers are not posts, and no request that gives these answers is claimed. -/
theorem runs_true : readAll.all (fun r => decide ((r.exec (steady true) row).lists = some (
    if r.name = "TopicIdsFilter" then ([0, 4], [1, 3, 5, 2])
    else if r.name = "PreviouslySeenPostsBackupFilter" ∨ r.name = "ViewerMutedKeywordFilter" ∨ r.name = "NewUserMinEngagementFilter" then (row, [])
    else halves))) = true := by decide +kernel
end PartitionFilterProof
