import RoundTripProof.Harness

/-! Small runs of the loop with the published texts. The kernel computes each. -/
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

/-- **A single repost is asked for, answered and merged under its own id.** The id of the original goes along in a field of its own and names no row. -/
def single : Case := { posts := [repost 2 1 3.5] }
theorem single_repost : single.run = ⟨.returned, [seen 2 3.5 3.5], [(2, 1, some (3.5 : Float).toBits)], [(2, (3.5 : Float).toBits)], []⟩ := by decide +kernel

/-- **An ordinary post with a score of zero.** There is a row, its score is zero, and no fallback is recorded. -/
def zero : Case := { posts := [post 1 0] }
theorem zero_row : zero.run = ⟨.returned, [seen 1 0 0], [(1, 0, some (0 : Float).toBits)], [(1, (0 : Float).toBits)], []⟩ := by decide +kernel

/-- Without its row the post has zero as well. Only the fallback tells the two apart. -/
theorem zero_dropped : zero.run { answer := some Edited.dropLast } = ⟨.returned, [seen 1 0 0], [(1, 0, some (0 : Float).toBits)], [], ["missing_candidate"]⟩ := by decide +kernel

/-- Two ordinary posts. -/
def two : Case := { posts := [post 1 3.5, post 2 2] }
theorem two_rows : two.run = ⟨.returned, [seen 1 3.5 3.5, seen 2 2 2], [(1, 0, some (3.5 : Float).toBits), (2, 0, some (2 : Float).toBits)],
    [(1, (3.5 : Float).toBits), (2, (2 : Float).toBits)], []⟩ := by decide +kernel

/-- **A row with zero is not a missing row.** The service clears the score of the second post, as content dedup does if both show one picture. The service then sends a row with `0.0`, and that
zero becomes the final score. -/
def cleared : Case := { two with site := server true fun l => .ok (l.set 1 none) }
theorem cleared_row : cleared.run = ⟨.returned, [seen 1 3.5 3.5, seen 2 0 2], [(1, 0, some (3.5 : Float).toBits), (2, 0, some (2 : Float).toBits)],
    [(1, (3.5 : Float).toBits), (2, (0 : Float).toBits)], []⟩ := by decide +kernel

/-- After a failed call the posts are those of `two_rows`, and a fallback is recorded. -/
theorem failed_call : { two with site := server (down := some (.str "down")) }.run =
    ⟨.returned, [seen 1 3.5 3.5, seen 2 2 2], [(1, 0, some (3.5 : Float).toBits), (2, 0, some (2 : Float).toBits)], [], ["rpc_error"]⟩ := by decide +kernel

/-- **xDS is down and DNS answers.** The request goes out twice, the same each time. The rows of the second call count, and no fallback is recorded. -/
theorem second_route : { two with xds := some (some (.str "down")) }.run =
    ⟨.returned, [seen 1 3.5 3.5, seen 2 2 2], [(1, 0, some (3.5 : Float).toBits), (2, 0, some (2 : Float).toBits), (1, 0, some (3.5 : Float).toBits), (2, 0, some (2 : Float).toBits)],
      [(1, (3.5 : Float).toBits), (2, (2 : Float).toBits)], []⟩ := by decide +kernel

/-- An original and its repost in one request, which For You does not send. Each has its own row. -/
def both : Case := { posts := [post 1 2, repost 2 1 3.5] }
theorem both_rows : both.run = ⟨.returned, [seen 1 2 2, seen 2 3.5 3.5], [(1, 0, some (2 : Float).toBits), (2, 1, some (3.5 : Float).toBits)],
    [(1, (2 : Float).toBits), (2, (3.5 : Float).toBits)], []⟩ := by decide +kernel

/-- **Two posts with one id**: the first takes the last row with it, so it gets the score of the second. The second has no row left. For You does not send such a list. That is why no id may repeat in `copy_round`. -/
theorem twice : { posts := [post 1 2, post 1 5] : Case }.run = ⟨.returned, [seen 1 5 2, seen 1 5 5], [(1, 0, some (2 : Float).toBits), (1, 0, some (5 : Float).toBits)],
    [(1, (2 : Float).toBits), (1, (5 : Float).toBits)], ["missing_candidate"]⟩ := by decide +kernel

end RoundTripProof.Examples
