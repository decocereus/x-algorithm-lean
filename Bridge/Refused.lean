import Bridge.Syntax

/-!
Field attributes that the parser once skipped. `#[cfg(..)]` can remove a field, so the tree of a
declaration with one must not be that of the declaration without it. No embedded declaration has an
attribute on a field, so all of them are refused, `#[serde(..)]` too.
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

end Bridge.Refused
