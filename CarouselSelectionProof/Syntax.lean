import LateSelectionProof.Syntax

/-!
`LateSelectionProof.parseItem` with two more forms, for `select_videos` and the functions that it calls.

* **A slice of `f32`.** `Bridge.accepts` refuses the type `f32`, because `Bridge.eval` has no `f32` arithmetic. A type `[f32]` alone computes nothing. Here the
  check sees `[f32]` as `[f64]`. The tree that is returned still says `f32`. What an element of such a slice is, a context has to say:
  `CarouselSelectionProof.num32` is a value on which every operator of `Bridge.eval` is stuck, so `f32` numbers cannot be added or compared by mistake.
* **A constant of type `f32`** whose literal is a whole number below `2 ^ 24`. Such a number is the same in `f32` and in `f64`, so reading the literal as `Bridge` does
  gives its value. Any other `f32` literal could be rounded, and is refused.

`f32` anywhere else stays refused, as `refused` shows. All other restrictions are those of `LateSelectionProof.parseItem`.
-/
namespace CarouselSelectionProof
open Bridge

/-- `[f32]` renamed to `[f64]`, for the check only. -/
def wide : List Tok → List Tok
  | .p '[' ' ' :: .id x :: .p ']' ' ' :: r => .p '[' ' ' :: .id (if x = "f32" then "f64" else x) :: .p ']' ' ' :: wide r
  | t :: r => t :: wide r
  | [] => []

/-- The tree of a whole item. -/
def tree (ts : List Tok) : Option Rs :=
  match item (LateSelectionProof.parse fuel) ts with
  | .ok r [] => some r
  | _ => none

/-- `const N: f32 = m;` for a whole number `m` below `2 ^ 24`. The literal `m / 10 ^ e` may have zeros after the point. -/
def wholeF32 : Rs → Bool
  | .const _ (.ty n .nil) (.flt m e) => n == "f32" && m % 10 ^ e == 0 && Nat.blt (m / 10 ^ e) (2 ^ 24)
  | _ => false

/-- Parse one Rust function, or a constant of type `f32`. `none` if anything is outside the fragment. -/
def parseItem (s : String) : Option Rs :=
  match lex (4 * fuel) false s.toList with
  | none => none
  | some ts => match tree ts with
    | none => none
    | some r =>
      if wholeF32 r || (SelectorProof.quietClosures r && (tree (wide ts)).any fun t => accepts (TopKProof.shown t)) then some r else none

open Lean Elab Command Term Meta in
/-- `carousel_item f "…"` adds `f.src`, its syntax tree `f` and `f.parses : parseItem f.src = some f`. The proof is `rfl`, so the kernel runs the parser. -/
elab "carousel_item " id:ident s:str : command => do
  let src := s.getString
  let some r := parseItem src | throwError "{id}: outside the Rust fragment"
  let n := (← getCurrNamespace) ++ id.getId
  liftTermElabM do
    addAndCompile <| .defnDecl {
      name := n ++ `src, levelParams := [], type := mkConst ``String
      value := mkStrLit src, hints := .abbrev, safety := .safe }
    addAndCompile <| .defnDecl {
      name := n, levelParams := [], type := mkConst ``Rs
      value := toExpr r, hints := .abbrev, safety := .safe }
    enableRealizationsForConst n
    let some' := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Rs) (mkConst n)
    let lhs := mkApp (mkConst ``parseItem) (mkConst (n ++ `src))
    let opt := mkApp (mkConst ``Option [0]) (mkConst ``Rs)
    addDecl <| .thmDecl {
      name := n ++ `parses, levelParams := []
      type := mkApp3 (mkConst ``Eq [1]) opt lhs some'
      value := mkApp2 (mkConst ``Eq.refl [1]) opt some' }

set_option maxRecDepth 100000 in
/-- What stays outside, each next to a form that is read: a number of type `f32`, a constant that `f32` rounds, and a whole number that `f32` cannot hold. -/
theorem refused :
    parseItem "fn f(a: f32) -> bool { true }" = none ∧ (parseItem "fn f(a: &[f32]) -> bool { true }").isSome ∧
    parseItem "const A: f32 = 0.1;" = none ∧ (parseItem "const A: f32 = 1.0;").isSome ∧
    parseItem "const A: f32 = 16777216.0;" = none ∧ (parseItem "const A: f32 = 16777215.0;").isSome := by decide +kernel

end CarouselSelectionProof
