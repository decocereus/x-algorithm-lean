import RoundTripProof.Examples

/-! Small runs of the loop with one text changed. The kernel computes each. -/
namespace RoundTripProof.Examples
open Bridge
open Bridge.Machine (f64)
open ForYou.Scoring (Post')
open ReplyPathProof
open RequestPathProof (whole asking cachedAsk named Marks Flags rowCtx buildCtx shapeFn)
open LocalValueProof.Witness (pow)
open OutcomeProof.Examples (Seen seen float)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- **If the service answered under the id of the original**, the repost would have no row and would keep its local score. The scores alone do not show it, the fallback does. -/
theorem answer_original : single.run { answer := some Edited.answerOriginal } =
    ⟨.returned, [seen 2 3.5 3.5], [(2, 1, some (3.5 : Float).toBits)], [(1, (3.5 : Float).toBits)], ["missing_candidate"]⟩ := by decide +kernel
/-- With the original in the request it would take the row of the repost: its score would be 3.5 and not 2. -/
theorem answer_original_both : both.run { answer := some Edited.answerOriginal } = ⟨.returned, [seen 1 3.5 2, seen 2 3.5 3.5],
    [(1, 0, some (2 : Float).toBits), (2, 1, some (3.5 : Float).toBits)], [(1, (2 : Float).toBits), (1, (3.5 : Float).toBits)], ["missing_candidate"]⟩ := by decide +kernel
/-- **If the home mixer asked under the id of the original**, the same would happen, with both published texts of the service. -/
theorem ask_original : single.run { ask := some Edited.askOriginal } =
      ⟨.returned, [seen 2 3.5 3.5], [(1, 1, some (3.5 : Float).toBits)], [(1, (3.5 : Float).toBits)], ["missing_candidate"]⟩ ∧
    both.run { ask := some Edited.askOriginal } = ⟨.returned, [seen 1 3.5 2, seen 2 3.5 3.5], [(1, 0, some (2 : Float).toBits), (1, 1, some (3.5 : Float).toBits)],
      [(1, (2 : Float).toBits), (1, (3.5 : Float).toBits)], ["missing_candidate"]⟩ := by decide +kernel
/-- **If the home mixer sent the score from before this scorer**, there would be none. The service would send a row with `0.0` for each post, and every post would end with zero.
No fallback is recorded then. -/
theorem ask_stale : both.run { ask := some Edited.askStale } =
    ⟨.returned, [seen 1 0 2, seen 2 0 3.5], [(1, 0, none), (2, 1, none)], [(1, (0 : Float).toBits), (2, (0 : Float).toBits)], []⟩ := by decide +kernel
/-- **If the service left out the last row**, the repost would keep its local score and the fallback would be recorded. -/
theorem drop_last : both.run { answer := some Edited.dropLast } = ⟨.returned, [seen 1 2 2, seen 2 3.5 3.5], [(1, 0, some (2 : Float).toBits), (2, 1, some (3.5 : Float).toBits)],
      [(1, (2 : Float).toBits)], ["missing_candidate"]⟩ := by decide +kernel
/-- **The row of the second post is missing**, with the server of `cleared_row`. The post keeps its local score and the fallback is recorded. With a row of zero it ends with zero and there is none. -/
theorem drop_cleared : cleared.run { answer := some Edited.dropLast } = ⟨.returned, [seen 1 3.5 3.5, seen 2 2 2], [(1, 0, some (3.5 : Float).toBits), (2, 0, some (2 : Float).toBits)],
      [(1, (3.5 : Float).toBits)], ["missing_candidate"]⟩ := by decide +kernel

end RoundTripProof.Examples
