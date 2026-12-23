import OutcomeProof.Edited
import OutcomeProof.Examples

/-! The edited texts give other results on the requests of `OutcomeProof/Examples.lean`, so the theorems are false for them. -/
namespace OutcomeProof.Changed
open Examples

def failed : Case := { posts := [aged 1, aged 2 (some 4)], dns := down }

/-- With an empty list after a failure, `Scorer::run` makes errors of it. The posts stay, and post 1 has no score at all. -/
theorem empty_on_error : failed.with Edited.emptyOnError Src.update =
    ⟨.returned, [(1, none, none), (2, none, some (Float.toBits 4))], [("rank", "dns"), ("record_fallback", "rpc_error")]⟩ := by decide +kernel

/-- Post 9 and the second post 2 have no score. -/
theorem mark_missing : (uneven.with Edited.markMissing Src.update).posts =
    [seen 1 4 7, seen 2 5 6, (2, none, some (Float.toBits 7)), (9, none, some (Float.toBits 7))] := by decide +kernel

/-- The weighted score 6 of the row is lost. -/
theorem own_weighted : (uneven.with Edited.ownWeighted Src.update).posts = [seen 1 4 7, seen 2 5 7, seen 2 7 7, seen 9 7 7] := by decide +kernel

/-- **Every id is lost**, and the list still has four posts. -/
theorem wrong_id : (uneven.with Src.score Edited.wrongId).posts = [seen 0 4 7, seen 0 5 6, seen 0 7 7, seen 0 7 7] := by decide +kernel

/-- The critic's 9 is used although its answer has an error. -/
theorem trust_errors : (let c : Case := { critical with phoenix := .gave (.ok (some ⟨"bad", [.bool true]⟩)) }
    c.with Src.score Src.update [("rank_with_cached_critic", callFn (OutcomeProof.base c.outside []) Edited.trustErrors)]).posts = [seen 1 9 4, seen 2 5 5] := by decide +kernel

/-- DNS is asked at the default. -/
theorem silent_retry : viaXds.with Src.score Src.update [("rank", callFn (OutcomeProof.base viaXds.outside []) Edited.silentRetry)] =
    ⟨.returned, [seen 1 3 7], [("rank", "xds"), ("rank", "dns")]⟩ := by decide +kernel

/-- The cached 4 is thrown away in additive mode. -/
theorem stale_cache : (failed.with Src.score Src.update [("local_scores", callFn (OutcomeProof.base failed.outside
      [("apply_with_decisions", lift (ColdProof.coldStartFn failed.outside.cold))]) Edited.staleCache)]).posts = [seen 1 7 7, seen 2 7 7] := by decide +kernel
end OutcomeProof.Changed
