import OuterSourceProof.Inputs

/-!
What the evaluator does at the edge of its fragment. A construct that it cannot read must be `stuck` and not take another branch. The small functions here are not X's.
-/
namespace OuterSource.Refused

def answer (s : String) (vs : List Val) : Option String := (parseItem s).map fun f =>
  match run {} f vs with
  | .gave (.int n) => toString n
  | .gave _ => "other"
  | .panicked => "panic"
  | .never => "never"
  | .stuck => "stuck"

/-- **No guess about a pattern.** A constant may equal the value under another name, and an alias or imported name may be the same variant. So these are `stuck`, though a later arm would match. -/
theorem patterns :
    let one := fun p v => answer ("fn f(x: T) -> u64 { match x { " ++ p ++ " => 1, _ => 2 } }") [v]
    one "Side::Above" (.tag "Side::Above") = some "1" ∧ one "Side::Above" (.tag "Side::Below") = some "2" ∧ one "None" (.some (.int 3)) = some "2" ∧ one "Some(_)" .none = some "2" ∧
    one "Ok(_)" (.err (.int 3)) = some "2" ∧ one "Side::FIRST" (.tag "Side::Above") = some "stuck" ∧ one "Alias::Above" (.tag "Side::Above") = some "stuck" ∧
    one "LIMIT" (.some (.int 3)) = some "stuck" ∧ one "EMPTY" .none = some "stuck" ∧ one "Other(_)" (.ok .unit) = some "stuck" := by decide +kernel

/-- **What is outside is `stuck`**: an unknown function, a closure that writes to a variable around it, and an operator that the evaluator does not have. -/
theorem outside :
    answer "fn f() -> u64 { unknown() }" [] = some "stuck" ∧
    answer "fn f(v: Vec<u64>) -> u64 { let mut n = 0; v.iter().map(|x| { n = x; x }).collect() }" [.list [.int 5]] = some "stuck" ∧
    answer "fn f(a: bool, b: bool) -> u64 { if a && b { 1 } else { 2 } }" [.bool false, .bool true] = some "stuck" ∧
    answer "fn f(a: u64, b: u64) -> u64 { a - b }" [.int 1, .int 2] = some "stuck" := by decide +kernel

end OuterSource.Refused
