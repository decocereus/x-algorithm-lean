import ServerProof.Example

/-!
Rust next to what the parser and the evaluator know, which they must not take for something else. The parser refuses it,
or a run of it is `stuck`. No theorem about a finished run then speaks of it.
-/
namespace ServerProof.Refused
open Bridge (Rs)
open Example (got services)

/-- **The parser.** `async move`, a struct pattern with `..`, other macros, an attribute inside a function, and text after
the item have no tree. The text beside each of the first three has one. -/
theorem parser_refuses :
    (parseItem "fn f() { let x = async { 1 }; }").isSome = true ∧
    parseItem "fn f() { let x = async move { 1 }; }" = none ∧
    (parseItem "fn f() { match x { S { a: b } => 1, _ => 2 } }").isSome = true ∧
    parseItem "fn f() { match x { S { a: b, .. } => 1, _ => 2 } }" = none ∧
    (parseItem "fn f() { tokio::join!(a, b) }").isSome = true ∧
    parseItem "fn f() { tokio::try_join!(a, b) }" = none ∧
    parseItem "fn f() { tokio::select!(a, b) }" = none ∧
    parseItem "fn f() { #[cfg(test)] return 1; }" = none ∧
    parseItem "fn f() { 1 } fn g() { 2 }" = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- The tree of an `async fn` says so in its return type. That of the `fn` does not. -/
theorem async_marked :
    let returns := fun s => (parseItem s).map fun | .fn _ _ t _ => t | t => t
    returns "async fn f() -> u64 { 1 }" = some (.ty "async" (.cons (.ty "u64" .nil) .nil)) ∧
    returns "fn f() -> u64 { 1 }" = some (.ty "u64" .nil) := by
  constructor <;> rfl

/-- Run a text without arguments. -/
def outcome (s : String) : Option Example.Got := (parseItem s).map fun f => (got (run ((services {}).world 2) f [] [])).1

/-- **The evaluator.** A `join!` of three, of a value that is no future, a function without a meaning, an unknown name, a
local that hides a macro and a sum of unlike values are `stuck`. -/
theorem evaluator_refuses :
    outcome "fn f() { tokio::join!(async { 1 }, async { 2 }) }" = some .value ∧
    outcome "fn f() { tokio::join!(async { 1 }, async { 2 }, async { 3 }) }" = some .stuck ∧
    outcome "fn f() { tokio::join!(1, async { 2 }) }" = some .stuck ∧
    outcome "fn f() { invented(1) }" = some .stuck ∧
    outcome "fn f() { missing }" = some .stuck ∧
    outcome "fn f() { let mut n = 0; n += true; n }" = some .stuck := by decide +kernel

end ServerProof.Refused
