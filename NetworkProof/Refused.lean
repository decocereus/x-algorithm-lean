import NetworkProof.Update

/-! What `NetworkProof.exec` makes of patterns that it cannot compare with the value. -/
namespace NetworkProof.Refused
open Bridge (Rs)
open ServerProof

/-- `update` writes 1 to `query.a` if `hydrated.m` matches the pattern and 2 if not. This is what is there afterwards. -/
def answer (pattern : String) (v : V Unit) : Option String := (parseItem ("fn update(&self, query: &mut Q, hydrated: Q) {
    if let " ++ pattern ++ " = hydrated.m { query.a = hydrated.yes; } else { query.a = hydrated.no; } }")).map fun f =>
  match (run (fun _ _ => none) f (.struct "Q" [("a", .nat 0)]) (.struct "Q" [("m", v), ("yes", .nat 1), ("no", .nat 2)])).bind (fieldOf "a") with
  | some (.nat n) => toString n
  | some _ => "other"
  | none => "stuck"

/-- **`if let` goes to `else` only if the value certainly fails the pattern.** With a constant or an imported name it is `stuck`, also
below `Some` and in a pair. Before 2026-12-23 it went to `else`, where compiled Rust takes the first branch.
`checks/NetworkFlag.py` runs each line in Rust. -/
theorem patterns :
    let one := fun s vs => vs.map (answer s)
    one "Some(n)" [.some (.nat 3), .none] = [some "1", some "2"] ∧
    one "None" [.none, .some (.nat 3)] = [some "1", some "2"] ∧
    one "Some(3)" [.some (.nat 3), .some (.nat 4), .none] = [some "1", some "2", some "2"] ∧
    one "(Some(a), Some(b))" [.tup [.some (.nat 3), .some (.nat 4)], .tup [.some (.nat 3), .none], .tup [.none, .none]] =
      [some "1", some "2", some "2"] ∧
    one "LIMIT" [.nat 3] = [some "stuck"] ∧
    one "Kind::FIRST" [.tag "Kind::DEFAULT"] = [some "stuck"] ∧
    one "Some(LIMIT)" [.some (.nat 3), .none] = [some "stuck", some "2"] ∧
    one "Some(Following)" [.some (.tag "RequestType::Following")] = [some "stuck"] ∧
    one "(LIMIT, Some(b))" [.tup [.nat 3, .some (.nat 4)], .tup [.nat 3, .none]] = [some "stuck", some "2"] := by decide +kernel

/-- The same for every such pattern and value. -/
theorem if_let_unread {X : Type} (inner : V X → V X → Option (V X)) {p e : Rs} {v : V X} (t f : Rs) {env : Env X} (is : value env e = some v)
    (none_ : matchPat p v none = none) (unread : matchPat p v (some .fails) = none) : exec inner (.ite (.letc p e) t f) env = none := by
  simp only [exec, is, Option.bind_some, none_, unread, Option.bind_none]

end NetworkProof.Refused
