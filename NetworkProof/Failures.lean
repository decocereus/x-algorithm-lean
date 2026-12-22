import NetworkProof.Example

/-! Failures, cached posts, another source and another text, as in `NetworkProof.Runs`. A module of its own, so both can be checked at once. -/
namespace NetworkProof.Example
open ServerProof

theorem hydrators_fail : ask { out 10 with fails := fun _ => true } five = .posts [101, 102] := by decide +kernel
theorem thunder_fails : ask { out 10 with thunderFails := true } five = .posts [] := by decide +kernel
theorem from_cache : ask { out 10 with stored := some [50] } five = .posts [150] := by decide +kernel
theorem cache_fails : ask { out 10 with stored := some [50], fails := (· == "CachedPostsQueryHydrator") } five = .posts [101, 102] := by decide +kernel
theorem pushed : ask (out 10) { five with pushToHomePostId := 90 } = .posts [101, 102, 90] := by decide +kernel
theorem edited_run : ask { out 10 with edited := true } five = .posts [101, 102, 140, 150] := by decide +kernel

end NetworkProof.Example
