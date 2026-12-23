import OuterFilterProof.Model

/-!
What the evaluator does at the edge of its fragment. A construct that it cannot read must be `stuck` and not take another branch. The small functions here are not X's.
`checks/OuterFilters.py` runs those of `agrees` in compiled Rust.
-/
namespace OuterFilter.Refused

/-- The answer of one function, in a world where no other function is known. -/
def answer (s : String) (vs : List (Val (Option Ad))) : Option String := (parseItem s).map fun f =>
  match call { reads := Small.reads, rounds := 3 } f vs with
  | .ok (.int n) _ => toString n
  | .ok (.bool b) _ => toString b
  | .ok _ _ => "other"
  | .panic => "panic"
  | .tired => "tired"
  | .stuck => "stuck"

/-- **`else` does not see the names of `if let`**, also if the pattern matched and a later condition failed. And what panics in Rust panics here. -/
theorem agrees :
    answer "fn scope(x: Option<u64>, n: u64) -> u64 { if let Some(n) = x && n > 9 { n } else { n } }" [.some (.int 3), .int 7] = some "7" ∧
    answer "fn scope(x: Option<u64>, n: u64) -> u64 { if let Some(n) = x && n > 9 { n } else { n } }" [.some (.int 12), .int 7] = some "12" ∧
    answer "fn scope(x: Option<u64>, n: u64) -> u64 { if let Some(n) = x && n > 9 { n } else { n } }" [.none, .int 7] = some "7" ∧
    answer "fn minus(a: u64, b: u64) -> u64 { a - b }" [.int 1, .int 2] = some "panic" ∧
    answer "fn at(v: Vec<u64>, i: usize) -> u64 { v[i] }" [.list [.int 5], .int 1] = some "panic" ∧
    answer "fn at(v: Vec<u64>, i: usize) -> u64 { v[i] }" [.list [.int 5], .int 0] = some "5" := by decide +kernel

/-- **No guess about a pattern.** A constant may equal the value under another name, and an alias or imported name may be the same variant. So these are `stuck`, though a later arm would match. -/
theorem patterns :
    let one := fun p v => answer ("fn f(x: T) -> u64 { match x { " ++ p ++ " => 1, _ => 2 } }") [v]
    one "Side::Above" (.tag "Side::Above") = some "1" ∧ one "Side::Above" (.tag "Side::Below") = some "2" ∧
    one "Side::FIRST" (.tag "Side::Above") = some "stuck" ∧ one "Alias::Above" (.tag "Side::Above") = some "stuck" ∧ one "LIMIT" (.int 3) = some "stuck" ∧
    one "RequestContext::Gap" (.context "RequestContext::Gap") = some "1" ∧ one "RequestContext::Gap" (.context "RequestContext::Launch") = some "2" ∧
    one "RequestContext::DEFAULT" (.context "RequestContext::Gap") = some "stuck" ∧ one "Gap" (.context "RequestContext::Gap") = some "stuck" := by decide +kernel

/-- **What is outside is `stuck`**: an unknown function, a closure that writes to a variable around it, and a `let` whose pattern may fail. A loop without end is `tired`. -/
theorem outside :
    answer "fn f() -> u64 { unknown() }" [] = some "stuck" ∧
    answer "fn f(v: Vec<u64>) -> u64 { let mut n = 0; v.iter().map(|x| { n += 1; x }).count() }" [.list [.int 5]] = some "stuck" ∧
    answer "fn f(x: Option<u64>) -> u64 { let Some(n) = x; n }" [.none] = some "stuck" ∧
    answer "fn f() -> u64 { while true { } 1 }" [] = some "tired" := by decide +kernel

end OuterFilter.Refused
