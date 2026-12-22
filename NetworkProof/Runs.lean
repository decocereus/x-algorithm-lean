import NetworkProof.Example

/-! The opt-out in requests of `NetworkProof.Example`, run by the kernel, one at a time. `NetworkFlag.lean` says what they show. -/
namespace NetworkProof.Example
open ServerProof

theorem no_opt_out : ask {} five = .posts [101, 102, 140, 150] := by decide +kernel
theorem in_time : ask (out 199) five = .posts [101, 102] := by decide +kernel
theorem too_late : ask (out 200) five = .posts [101, 102, 140, 150] := by decide +kernel
/-- The same answer, which `timeout` still picks up. -/
theorem late : ask { viewer := .returns 200 true (some optedOut) } five = .posts [101, 102] := by decide +kernel
theorem silent : ask { viewer := .hangs } five = .posts [101, 102, 140, 150] := by decide +kernel
theorem asked_for : ask { viewer := .hangs } { five with inNetworkOnly := true } = .posts [101, 102] := by decide +kernel

end NetworkProof.Example
