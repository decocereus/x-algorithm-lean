import RankOrderProof.Edited
import RankOrderProof.Order

/-!
One small request in exact arithmetic, on both paths of the parsed `rank` and of the two edited texts. What the value model, content dedup, the critic
and DPP do is made up.
-/
namespace RankOrderProof.Cases
open ReplyPathProof
open ReplyPathProof.Examples (Case Shown params settings)
open Bridge (Val FloatModel rat)
open ScoringInputs (Ans)
open ForYou.Scoring (Arith VmOut)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## 1. The stages -/

/-- Posts 1 and 2 count as repeats. The one with the lower score loses it. -/
def better : List (Option Rat) → Ans (List (Option Rat))
  | [some a, some b, c] => .ok (if a < b then [none, some b, c] else [some a, none, c])
  | l => .ok l
/-- The critic likes post 1. It does not bring back a score that is gone. -/
def raise : List (Option Rat) → Ans (List (Option Rat))
  | [some a, b, c] => .ok [some (a + 3), b, c]
  | l => .ok l
/-- The value model gives the posts 6, 8 and 3. -/
def made : VmOut Rat := ⟨⟨[7, 8, 9], [6, 8, 3]⟩, false, none⟩

/-- A server without DPP. Content dedup and the critic are on. -/
def bare : Case := { table := params [("CriticWeight", .flt 1)], model := .ok made, dedup := better, critic := raise }
/-- A server with DPP, which here adds 100 to each score that it gets. -/
def withDpp : Case := { bare with server := ⟨some settings, false, true⟩, diversify := fun _ _ l => .ok (l.map fun s => (s.map (· + 100)).getD 0) }

/-! ## 2. The published order and the other one -/

/-- Post 1 loses its score to post 2, and the critic has nothing to raise. -/
theorem bare_runs : bare.run = .rows [(1, 0, some 7, []), (2, 8, some 8, []), (3, 3, some 9, [])] := by decide +kernel
/-- Raised first, post 1 is the better one, and post 2 loses its score. -/
theorem bare_swapped : bare.run Edited.plainSwapped = .rows [(1, 9, some 7, []), (2, 0, some 8, []), (3, 3, some 9, [])] := by decide +kernel
/-- DPP sees the scores after both. -/
theorem with_runs : withDpp.run = .rows [(1, 0, some 7, []), (2, 108, some 8, []), (3, 103, some 9, [])] := by decide +kernel
theorem with_swapped : withDpp.run Edited.dppSwapped = .rows [(1, 109, some 7, []), (2, 0, some 8, []), (3, 103, some 9, [])] := by decide +kernel
/-- Each edit is about one path only. -/
theorem other_path : bare.run Edited.dppSwapped = bare.run ∧ withDpp.run Edited.plainSwapped = withDpp.run := by decide +kernel

/-! ## 3. A DPP that always panics -/

def mute : Case := { bare with diversify := fun _ _ _ => .panic }
def muteDpp : Case := { withDpp with diversify := fun _ _ _ => .panic }
def muteTopic : Case := { muteDpp with topic := true }

/-- Without DPP on the server nobody notices. -/
theorem mute_runs : mute.run = .rows [(1, 0, some 7, []), (2, 8, some 8, []), (3, 3, some 9, [])] := by decide +kernel
/-- Nor for a topic request to a server that has it, at the published switches. -/
theorem topic_runs : muteTopic.run = .rows [(1, 0, some 7, []), (2, 8, some 8, []), (3, 3, some 9, [])] := by decide +kernel
/-- Any other request to that server gets an error. -/
theorem dpp_fails : muteDpp.run = .error "String" := by decide +kernel

/-! ## 4. The conditions hold for these calls -/

/-- The published switches with a critic. -/
def turned {α : Type} [Arith α] (fm : FloatModel α) (w : α) : Switches α := { Witness.switches fm with critic := w }
theorem has_turned {α : Type} [Arith α] (fm : FloatModel α) (w : α) : Has (("CriticWeight", .flt w) :: ScoringInputs.publishedTable fm) (turned fm w) := by
  constructor <;> first | rfl | exact ⟨by show 150 < 2 ^ 32; decide, by show 0 < 2 ^ 32; decide, by show 200 < 2 ^ 32; decide, by show 35 < 2 ^ 32; decide⟩

theorem bare_holds : Holding (resolved bare.outside bare.server bare.call) (some (turned rat 1)) := by
  have e : resolved bare.outside bare.server bare.call = some (("CriticWeight", .flt 1) :: ScoringInputs.publishedTable rat) := rfl
  rw [e]
  exact has_turned rat 1
theorem with_holds : Holding (resolved withDpp.outside withDpp.server withDpp.call) (some (turned rat 1)) := by
  have e : resolved withDpp.outside withDpp.server withDpp.call = some (("CriticWeight", .flt 1) :: ScoringInputs.publishedTable rat) := rfl
  rw [e]
  exact has_turned rat 1

theorem bare_gives : ModelGives bare.outside bare.server bare.call .none (some (turned rat 1)) (.ok (some made)) := by
  show Computes _ _ _ _ _ _ _
  unfold Computes
  rfl
theorem with_gives : ModelGives withDpp.outside withDpp.server withDpp.call .none (some (turned rat 1)) (.ok (some made)) := by
  show Computes _ _ _ _ _ _ _
  unfold Computes
  rfl

theorem bare_path : usesDpp bare.server bare.call (some (turned rat 1)) = false := rfl
theorem with_path : withDpp.server.dpp = some settings ∧ dppOn (some (turned rat 1)) withDpp.call.core.topic = true := ⟨rfl, rfl⟩
theorem with_fits : Fits rat withDpp.call where
  overrides o h := absurd (show (none : Option (Overrides Rat)) = some o from h) (by simp)
  unit := by show decide _ = true; decide +kernel

end RankOrderProof.Cases
