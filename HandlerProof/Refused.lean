import HandlerProof.Example

/-!
Rust next to what this parser adds and next to what the four servers can call. The parser refuses it, or a run of it is
`stuck`, so no theorem about a finished run speaks of it.
-/
namespace HandlerProof.Refused
open Bridge (Rs)
open ServerProof
open HandlerProof.Example (servers End)

/-- **The parser.** It reads `info!`, which `ServerProof.parseItem` refuses, and gives `a.0` the tree of a call. Another bare macro, a struct
pattern with `..` and text after the item have no tree. -/
theorem parser_refuses :
    (parseItem "fn f() { info!(\"a\", b); 1 }").isSome = true ∧
    ServerProof.parseItem "fn f() { info!(\"a\", b); 1 }" = none ∧
    parseItem "fn f() { debug!(\"a\", b); 1 }" = none ∧
    parseItem "fn f() { a.0 }" = some (.fn "f" .nil (.tup .nil) (.blk (.cons (.mcall (.var "a") "0" .nil .nil) .nil))) ∧
    parseItem "fn f() { match a { S { b: c, .. } => 1 } }" = none ∧
    parseItem "fn f() { 1 } fn g() { 2 }" = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- Run a text on some arguments. -/
def outcome (s : String) (as : List (V Nat)) : Option End := (parseItem s).map fun f => (HandlerProof.Example.got (run ((servers {}).world (protoV {}) 7) f as [])).1

/-- **The evaluator.** Only the first field of a tuple has a meaning. A server knows its own methods, and a pipeline only the four
names of `Servers.future`. -/
theorem evaluator_refuses :
    let T := servers {}
    let q := queryV (T.S.queryAt { viewerId := 5 } [] .scoredPosts {} none [])
    outcome "fn f(x: X) -> X { Ok(x.0) }" [.tup [.nat 1, .nat 2]] = some .answered ∧
    outcome "fn f(x: X) -> X { Ok(x.1) }" [.tup [.nat 1, .nat 2]] = some .stuck ∧
    outcome "async fn f(s: X, q: X) -> X { s.run_pipeline(q).await }" [T.scoredServer, q] = some .answered ∧
    outcome "async fn f(s: X, q: X) -> X { s.run_pipeline(q).await }" [T.rankedServer, q] = some .stuck ∧
    outcome "async fn f(s: X, q: X) -> X { let r = s.execute(q).await; Ok(r) }" [.obj "PhoenixCandidatePipeline", q] = some .answered ∧
    outcome "async fn f(s: X, q: X) -> X { let r = s.execute(q).await; Ok(r) }" [.obj "ReverseChronPostsPipeline", q] = some .stuck ∧
    outcome "async fn f(s: X, q: X) -> X { let r = s.execute_twice(q).await; Ok(r) }" [.obj "PhoenixCandidatePipeline", q] = some .stuck := by
  decide +kernel

end HandlerProof.Refused
