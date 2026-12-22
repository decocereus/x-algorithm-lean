import TopKProof.Context

/-!
What `TopKProof.parseItem` refuses, and what it accepts next to it. Each pair differs in one thing.

The kernel runs the parser on each text. Without the rules, the trees would hide an effect or a variable.
`checks/TopKSelection.py` compiles the refused programs of `mutable_reference`, `lent_to_closure` and
`named_in_template` with rustc and sees the effect.
-/
namespace TopKProof.Refused
set_option maxRecDepth 100000

/-- `mut r: &[u8]`: `take_first` moves `r`, so a later call sees other bytes. Without `mut` it cannot. -/
theorem mutable_reference :
    parseItem "fn f(mut r: &[u8], v: Vec<u64>) -> Vec<u64> { v.into_iter().map(|a| r.take_first()).collect() }" = none ∧
    (parseItem "fn f(r: &[u8], v: Vec<u64>) -> Vec<u64> { v.into_iter().map(|a| r.take_first()).collect() }").isSome := by
  decide +kernel

/-- `make` could return a closure that writes `n` through the `&mut` it was given. -/
theorem lent_to_closure :
    parseItem "fn f() -> u64 { let mut n = 1u64; let g = make(&mut n); g(1u64); n }" = none ∧
    (parseItem "fn f() -> u64 { let mut n = 1u64; let g = make(&n); g(1u64); n }").isSome := by
  decide +kernel

/-- A closure that changes what it captured must be `mut`. -/
theorem counting_closure :
    parseItem "fn f() -> u64 { let mut g = make(); g(1u64) }" = none ∧
    (parseItem "fn f() -> u64 { let g = make(); g(1u64) }").isSome := by
  decide +kernel

/-- `{x}` reads the variable `x`, which the tree would not show. -/
theorem named_in_template :
    parseItem "fn f(x: &str) -> String { format!(\"{x}.run\") }" = none ∧
    (parseItem "fn f(x: &str) -> String { format!(\"{}.run\", x) }").isSome := by
  decide +kernel

/-- An owned, a mutably borrowed and a shadowed receiver. -/
theorem unknown_receiver :
    parseItem "fn f(r: S, v: Vec<u64>) -> Vec<u64> { v.into_iter().map(|a| r.look(a)).collect() }" = none ∧
    parseItem "fn f(r: &mut S, v: Vec<u64>) -> Vec<u64> { v.into_iter().map(|a| r.look(a)).collect() }" = none ∧
    parseItem "fn f(r: &S, v: Vec<u64>) -> Vec<u64> { let r = make(); v.into_iter().map(|a| r.look(a)).collect() }" = none ∧
    parseItem "fn f((mut r, s): &(S, S), v: Vec<u64>) -> Vec<u64> { v.into_iter().map(|a| r.look(a)).collect() }" = none := by
  decide +kernel

/-- `move` anywhere but at the end of a block, and a macro that is not `format!`. -/
theorem other_forms :
    parseItem "fn f(v: Vec<u64>) -> Vec<u64> { v.into_iter().map(move |x| x).collect() }" = none ∧
    parseItem "fn f() -> u64 { let g = move |x| x; g(1u64) }" = none ∧
    parseItem "fn f(x: &str) -> String { concat!(\"{}\", x) }" = none := by
  decide +kernel

/-- A closure that is not an argument has no meaning, whatever the context. -/
theorem closure_is_stuck {F : Type} (G : Bridge.Ctx F) (ps b : Bridge.Rs) (s : Bridge.Env F) :
    ∃ why, Bridge.eval G (.clos ps b) s = .stuck why := ⟨_, rfl⟩

end TopKProof.Refused
