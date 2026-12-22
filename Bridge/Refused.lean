import Bridge.Syntax

/-!
What the parser once misread: attributes on fields, and the end of a statement or `match` arm.

## Field attributes

The parser once skipped them. `#[cfg(..)]` can remove a field, so the tree of a declaration with one must
not be that of the declaration without it. No embedded declaration has an attribute on a field, so all of
them are refused, `#[serde(..)]` too.
-/
namespace Bridge.Refused
open Bridge

/-- The rule for any continuation `self`. So it also holds for the parsers in other folders that leave
`fields` to `Bridge.step`, whatever they add elsewhere. -/
theorem field_attribute (self : Mode → P Rs) (r : List Tok) :
    step self .fields (.p '#' ' ' :: r) = .err (.p '#' ' ' :: r) := rfl

def plain : Rs :=
  .structDecl "S" (.cons (.param (.var "a") (.ty "u64" .nil)) (.cons (.param (.var "b") (.ty "u64" .nil)) .nil))

/-- Fields without attributes are read, with or without `pub`, a comment or a last comma. -/
theorem plain_fields :
    parseItem "struct S { a: u64, b: u64 }" = some plain ∧
    parseItem "pub struct S {\n    /// #[cfg(test)]\n    pub a: u64,\n    pub b: u64,\n}" = some plain ∧
    parseItems "struct S { a: u64, b: u64 }" = some (.cons plain .nil) := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

/-- `parseItem` refuses an attribute on the first, a middle or the last field, and before `}`. -/
theorem parseItem_attribute :
    parseItem "struct S { #[cfg(test)] a: u64, b: u64 }" = none ∧
    parseItem "struct S { a: u64, #[cfg(feature = \"x\")] pub b: u64 }" = none ∧
    parseItem "struct S { a: u64, #[cfg(not(test))] b: u64, c: u64 }" = none ∧
    parseItem "struct S { a: u64, pub #[cfg(test)] b: u64 }" = none ∧
    parseItem "struct S { a: u64, #[cfg_attr(test, serde(skip))] b: u64 }" = none ∧
    parseItem "struct S { #[serde(default)] #[cfg(test)] a: u64, b: u64 }" = none ∧
    parseItem "struct S { a: u64, #[serde(default)] b: u64 }" = none ∧
    parseItem "struct S { a: u64, b: u64, #[cfg(test)] }" = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- `parseItems` refuses the whole text if one declaration in it has such a field. -/
theorem parseItems_attribute :
    parseItems "struct S { a: u64, #[cfg(test)] b: u64 }" = none ∧
    parseItems "const N: u64 = 1; struct S { #[cfg(test)] a: u64, b: u64 } const M: u64 = 2;" = none ∧
    (parseItems "const N: u64 = 1; struct S { a: u64, b: u64 } const M: u64 = 2;").isSome := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

/-! ## Where a statement or an arm ends

Rust ends an `if`, `match`, `for` or block at its `}` when it is a statement or the body of a `match` arm.
Only `.` and `?` continue it. The parser once read `match x { .. } (a)` as a call and `match x { .. } [a]` as
an index there. No embedded text has such a form. The trees below are those of `rustc`. -/

/-- The grammar without `accepts`, which `ScoringInputs.readItem` uses. -/
def read (s : String) : Option Rs :=
  match lex (4 * fuel) false s.toList with
  | none => none
  | some ts => match item (parse fuel) ts with
    | .ok r [] => some r
    | _ => none

/-- `t` neither calls a method, reads a field nor is `?`. -/
def Ends (t : Tok) : Prop := t ≠ .p '.' ' ' ∧ ∀ c, t ≠ .p '?' c

theorem continues_ends {t : Tok} (h : Ends t) (k : List Tok) : continues (t :: k) = false := by
  unfold continues
  split
  · rename_i e; exact absurd (List.cons.inj e).1 h.1
  · rename_i e; exact absurd (List.cons.inj e).1 (h.2 _)
  · rfl

/-- A bare `match` ends at its `}`, whatever follows except `.` and `?`. This holds for any continuation
`self`, so also for the parsers in other folders that leave statements and arms to `Bridge.step`. -/
theorem match_ends (self : Mode → P Rs) {r k : List Tok} {t : Tok} {m : Rs}
    (h : matchE self r = .ok m (t :: k)) (e : Ends t) : blockEnd self (.kw 5 :: r) = .ok (m, true) (t :: k) := by
  simp [blockEnd, bind, P.bind, h, continues_ends e]

/-- The same for an `if`, `for` or block. -/
theorem block_ends (self : Mode → P Rs) {ts k : List Tok} {t : Tok} {b : Rs} (n : ∀ r, ts ≠ .kw 5 :: r)
    (h : self (.unary false) ts = .ok b (t :: k)) (e : Ends t) : blockEnd self ts = .ok (b, true) (t :: k) := by
  simp [blockEnd, bind, P.bind, h, continues_ends e]

/-- After a bare `match`, `(` starts the next statement. -/
theorem statement_paren (self : Mode → P Rs) {r k : List Tok} {m : Rs}
    (h : matchE self r = .ok m (.p '(' ' ' :: k)) :
    step self .stmts (.kw 5 :: r) = (do let t ← self .stmts; return Rs.cons m t : P Rs) (.p '(' ' ' :: k) := by
  have := match_ends self h ⟨by decide, by intro c; simp⟩
  simp [step, blockLike, bind, P.bind, this, opt, peek]

/-- After a bare `match`, `[` starts the next statement. -/
theorem statement_bracket (self : Mode → P Rs) {r k : List Tok} {m : Rs}
    (h : matchE self r = .ok m (.p '[' ' ' :: k)) :
    step self .stmts (.kw 5 :: r) = (do let t ← self .stmts; return Rs.cons m t : P Rs) (.p '[' ' ' :: k) := by
  have := match_ends self h ⟨by decide, by intro c; simp⟩
  simp [step, blockLike, bind, P.bind, this, opt, peek]

def n1 : Rs := .int 1 ""
def n2 : Rs := .int 2 ""
/-- `match a { _ => 1 }` -/
def bare : Rs := .mtch (.var "a") (.cons (.arm .wild .nil n1) .nil)
/-- `fn f() { ss }` -/
def body (ss : Rs) : Rs := .fn "f" .nil (.tup .nil) (.blk ss)

/-- Two statements, for `parseItem` and for the grammar alone. -/
theorem match_statement :
    parseItem "fn f() { match a { _ => 1 } (1, 2) }" = some (body (.cons bare (.cons (.tup (.cons n1 (.cons n2 .nil))) .nil))) ∧
    parseItem "fn f() { match a { _ => 1 } (1) }" = some (body (.cons bare (.cons n1 .nil))) ∧
    parseItem "fn f() { match a { _ => 1 } (1); }" = some (body (.cons bare (.cons (.semi n1) .nil))) ∧
    parseItem "fn f() { match a { _ => 1 }\n // next\n [1] }" = some (body (.cons bare (.cons (.arr (.cons n1 .nil)) .nil))) ∧
    parseItem "fn f() { { match a { _ => 1 } () } }" = some (body (.cons (.blk (.cons bare (.cons (.tup .nil) .nil))) .nil)) ∧
    read "fn f() { match a { _ => 1 } (1, 2) }" = some (body (.cons bare (.cons (.tup (.cons n1 (.cons n2 .nil))) .nil))) ∧
    read "fn f() { match a { _ => 1 } [1] }" = some (body (.cons bare (.cons (.arr (.cons n1 .nil)) .nil))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- A method, `?` or `;` after the `}` is read as before, and so is a call of what a method returned. -/
theorem match_statement_goes_on :
    read "fn f() { match a { _ => 1 }.g(1) }" = some (body (.cons (.mcall bare "g" .nil (.cons n1 .nil)) .nil)) ∧
    read "fn f() { match a { _ => 1 }?(1) }" = some (body (.cons (.call (.tryE bare) (.cons n1 .nil)) .nil)) ∧
    read "fn f() { match a { _ => 1 }.g()(1) }" = some (body (.cons (.call (.mcall bare "g" .nil .nil) (.cons n1 .nil)) .nil)) ∧
    read "fn f() { match a { _ => 1 }; (1) }" = some (body (.cons (.semi bare) (.cons n1 .nil))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

/-- Inside a larger expression, a `(` or `[` after the `}` still calls or indexes. -/
theorem match_expression :
    read "fn f() { let y = match a { _ => 1 } (1); }" = some (body (.cons (.letS (.var "y") .nil (.call bare (.cons n1 .nil)) .nil) .nil)) ∧
    read "fn f() { let y = match a { _ => 1 } [1]; }" = some (body (.cons (.letS (.var "y") .nil (.index bare n1) .nil) .nil)) ∧
    read "fn f() { (match a { _ => 1 }) (1) }" = some (body (.cons (.call bare (.cons n1 .nil)) .nil)) ∧
    read "fn f() { y = match a { _ => 1 } [1]; }" = some (body (.cons (.semi (.assign (.var "y") (.index bare n1))) .nil)) ∧
    read "fn f() { return match a { _ => 1 } (1); }" = some (body (.cons (.semi (.ret (.call bare (.cons n1 .nil)))) .nil)) ∧
    read "fn f() { g(match a { _ => 1 } (1)) }" = some (body (.cons (.call (.var "g") (.cons (.call bare (.cons n1 .nil)) .nil)) .nil)) ∧
    read "fn f() { g(1) }" = some (body (.cons (.call (.var "g") (.cons n1 .nil)) .nil)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- `match b { 1 => e, p => 2 }` -/
def arms (e p : Rs) : Rs := body (.cons (.mtch (.var "b") (.cons (.arm n1 .nil e) (.cons (.arm p .nil n2) .nil))) .nil)

/-- In an arm, what follows the `}` is the pattern of the next arm. -/
theorem arm_ends :
    parseItem "fn f() { match b { 1 => match a { _ => 1 } (1) => 2 } }" = some (arms bare n1) ∧
    parseItem "fn f() { match b { 1 => match a { _ => 1 } (1) | 2 => 2 } }" = some (arms bare (.alt n1 n2)) ∧
    parseItem "fn f() { match b { 1 => match a { _ => 1 } [1] | 2 => 2 } }" = some (arms bare (.alt (.arr (.cons n1 .nil)) n2)) ∧
    parseItem "fn f() { match b { 1 => { 1 } &&1 | 2 => 2 } }" = some (arms (.blk (.cons n1 .nil)) (.alt n1 n2)) ∧
    read "fn f() { match b { 1 => match a { _ => 1 }.g(1), 2 => 2 } }" = some (arms (.mcall bare "g" .nil (.cons n1 .nil)) n2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- Refused, and once misread: a negative or range pattern after an arm, a range after a statement, and a
method or call after a block that an operator, `return` or closure starts with. In the last four, Rust applies the
method or call to the block alone. -/
theorem refused_ends :
    read "fn f() { match b { 1 => { 1 } -1 | 2 => 2 } }" = none ∧
    read "fn f() { match b { 1 => { 1 } ..1 | 2 => 2 } }" = none ∧
    read "fn f() { match a { _ => 1 } ..1 }" = none ∧
    read "fn f() { if a { } ..1 }" = none ∧
    read "fn f() { return { a }.g(); }" = none ∧
    read "fn f() { return if a { b } else { c } (1); }" = none ∧
    read "fn f() { -{ a }.g() }" = none ∧
    read "fn f() { |x| { x } (1) }" = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- After a method, field or `?`, the statement no longer ends at the `}`. Rust reads `&` and `|` as operators
there, which the grammar does not have. The first three were once read as two statements. The third is not Rust. -/
theorem refused_operator :
    read "fn f() { match a { _ => 1 }.k & b }" = none ∧
    read "fn f() { match a { _ => 1 }.g() |x| 1 }" = none ∧
    read "fn f() { if a { b } else { c }?\n g(1); }" = none ∧
    read "fn f() { match a { _ => 1 } &b }" = some (body (.cons bare (.cons (.addr (.var "b")) .nil))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

end Bridge.Refused
