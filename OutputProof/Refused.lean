import OutputProof.Outside
import OutputProof.Laws

/-! What `OutputProof.matchPat` makes of patterns: what it compares, and what is `stuck`. `checks/TimelineOutput.py` runs the same
functions in compiled Rust. -/
namespace OutputProof.Refused
open Bridge (Rs)
open ServerProof (V)

variable {X : Type}

/-- Run a function of one argument. The answer is the number or name that it returns. -/
def answer (s : String) (v : V Unit) : Option String := (parseItem s).map fun f =>
  match run ⟨true, fun _ => none, fun _ _ => .stuck⟩ f [v] with
  | .ok (.nat n) => toString n
  | .ok (.tag t) => t
  | .stuck => "stuck"
  | _ => "other"

/-- What the patterns that have a meaning give, in the order of the values. -/
theorem patterns_read :
    let one := fun (s : String) vs => vs.map fun v => answer s v
    one "fn f(x: bool) -> u8 { match x { true => 1, _ => 2 } }" [.bool true, .bool false] = [some "1", some "2"] ∧
    one "fn f(x: u8) -> u8 { match x { 3 | 4 => 1, _ => 2 } }" [.nat 3, .nat 4, .nat 5] = [some "1", some "1", some "2"] ∧
    one "fn f(x: i64) -> u8 { match x { 3 => 1, _ => 2 } }" [.int 3, .int (-3)] = [some "1", some "2"] ∧
    one "fn f(x: &str) -> u8 { match x { \"a\" => 1, _ => 2 } }" [.str "a", .str "b"] = [some "1", some "2"] ∧
    one "fn f(x: Option<Kind>) -> u8 { match x { Some(Kind::Ab) => 1, None => 3, _ => 2 } }"
      [.some (.tag "Kind::Ab"), .some (.tag "Kind::Cd"), .none] = [some "1", some "2", some "3"] ∧
    one "fn f(x: Kind) -> u8 { match x { Kind::Ef(3) => 1, Kind::Ef(n) => n, Kind::Ab => 7, _ => 2 } }"
      [.con "Kind::Ef" (.nat 3), .con "Kind::Ef" (.nat 5), .tag "Kind::Ab", .tag "Kind::Cd"] = [some "1", some "5", some "7", some "2"] ∧
    one "fn f(x: (Kind, bool)) -> u8 { match x { (Kind::Ab, true) => 1, (_, false) => 3, _ => 2 } }"
      [.tup [.tag "Kind::Ab", .bool true], .tup [.tag "Kind::Ab", .bool false], .tup [.tag "Kind::Cd", .bool true]] =
      [some "1", some "3", some "2"] ∧
    one "fn f(x: Kind) -> u8 { if let Kind::Ab | Kind::Cd = x { 1 } else { 2 } }"
      [.tag "Kind::Ab", .tag "Kind::Cd", .con "Kind::Ef" (.nat 1)] = [some "1", some "1", some "2"] ∧
    one "fn f(x: Result<Kind, u8>) -> u8 { match x { Ok(Kind::Ab) => 1, Err(n) => n, Ok(_) => 2 } }"
      [.ok (.tag "Kind::Ab"), .ok (.tag "Kind::Cd"), .err (.nat 9)] = [some "1", some "2", some "9"] ∧
    -- A guard that is false goes on to the next arm.
    one "fn f(x: Option<u8>) -> u8 { match x { Some(n) if n > 3 => n, Some(_) => 1, None => 2 } }"
      [.some (.nat 7), .some (.nat 3), .none] = [some "7", some "1", some "2"] ∧
    one "fn f(x: Kind) -> u8 { match x { Kind::low => 1, Kind::with(n) => n, _ => 2 } }"
      [.tag "Kind::low", .con "Kind::with" (.nat 4), .tag "Kind::Ab"] = [some "1", some "4", some "2"] := by decide +kernel

/-- **Patterns that this file cannot compare with the value are `stuck`**, although a later arm would match. Before 2026-12-23 each of
these went on to `_` or `else` and gave 2. -/
theorem patterns_refused :
    let one := fun s v => answer ("fn f(x: T) -> u8 { match x { " ++ s ++ " => 1, _ => 2 } }") v
    one "LIMIT" (.nat 3) = some "stuck" ∧
    one "params::LIMIT" (.nat 3) = some "stuck" ∧
    one "Kind::FIRST" (.tag "Kind::DEFAULT") = some "stuck" ∧
    one "Following" (.tag "RequestType::Following") = some "stuck" ∧
    one "Self::Following" (.tag "RequestType::Following") = some "stuck" ∧
    one "Alias::Following" (.tag "RequestType::Following") = some "stuck" ∧
    one "[a, b]" (.list [.nat 1, .nat 2]) = some "stuck" ∧
    one "(a, b, c)" (.tup [.nat 1, .nat 2, .nat 3]) = some "stuck" ∧
    one "Point { a, b }" (.struct "Point" [("a", .nat 1), ("b", .nat 2)]) = some "stuck" ∧
    one "Some(LIMIT)" (.some (.nat 3)) = some "stuck" ∧
    one "Some(LIMIT)" .none = some "2" ∧
    one "(true, LIMIT)" (.tup [.bool true, .nat 3]) = some "stuck" ∧
    one "(true, LIMIT)" (.tup [.bool false, .nat 3]) = some "2" ∧
    one "LIMIT | 3" (.nat 3) = some "stuck" ∧
    one "3 | LIMIT" (.nat 3) = some "1" ∧
    answer "fn f(x: T) -> u8 { if let LIMIT = x { 1 } else { 2 } }" (.nat 3) = some "stuck" ∧
    answer "fn f(x: T) -> u8 { if let Some(LIMIT) = x { 1 } else { 2 } }" (.some (.nat 3)) = some "stuck" := by decide +kernel

/-- The two enums of which the text names some values and gives `_` to the rest. -/
theorem others_read :
    ([.normal, .compact, .large, .other].map fun d : Display => answer "fn f(x: FlipRelevanceDisplayType) -> u8 { match x {
      FlipRelevanceDisplayType::NORMAL => 1, FlipRelevanceDisplayType::COMPACT => 2, FlipRelevanceDisplayType::LARGE => 3, _ => 4 } }" d.v) =
      [some "1", some "2", some "3", some "4"] ∧
    ([.geo, .newUser, .other].map fun c : Context => answer
      "fn f(x: ContextType) -> u8 { match x { wtf_proto::ContextType::Geo => 1, wtf_proto::ContextType::NewUser => 2, _ => 3 } }" c.v) =
      [some "1", some "2", some "3"] := by decide +kernel

/-- If this file cannot compare a pattern with the value, `match` is `stuck`, whatever its guard and the later arms are. -/
theorem arm_unread (W : World X) (deep : Rs → Env X → Res X (V X)) {v : V X} {p : Rs} (g b r : Rs) (env : Env X)
    (unread : matchPat p v = none) : arms W deep v (.cons (.arm p g b) r) env = .stuck := by
  simp only [arms, unread, onMatch]

/-- The same for `if let`. It does not reach `else`. -/
theorem if_let_unread (W : World X) (deep : Rs → Env X → Res X (V X)) {v : V X} {x : String} {p : Rs} (t f : Rs) {env : Env X}
    (is : ServerProof.lookup x env = some v) (unread : matchPat p v = none) :
    eval W deep (.ite (.letc p (.var x)) t f) env = .stuck := by
  simp only [eval, is, orStuck, ok_bind, unread, onMatch]

end OutputProof.Refused
