import Bridge.Syntax

/-!
The parser for the pipelines in `home-mixer/candidate_pipeline/`: a constructor, or a whole
`impl CandidatePipeline<..> for T { .. }`.

It is `Bridge.step` with one addition, and two more kinds of items. Each new tree uses a name that contains a
keyword or a space, so no other Rust text can produce it.

| Rust | Tree |
| --- | --- |
| `dyn A + B` | `ty "dyn" [A, B]` |
| `async fn f(..) -> T`, with any visibility | `fn f`, with return type `ty "async" [T]` |
| `impl T<..> for S { fns }` | `struct "impl T for S"` with the functions, and the arguments of `T` |

`e.await` needs no addition. `Bridge.step` reads it as the field `await`, a keyword that cannot name a field.

An attribute, a block comment, a macro other than `vec!` and `matches!`, a generic `impl` and anything else in an
`impl` than functions are refused. `Bridge.accepts` is not used, because it states what `Bridge.eval` cannot
handle. `WiringProof.eval` gives nothing for what it does not know.
-/
namespace WiringProof
open Bridge

/-- The bounds after `dyn A`. -/
def bounds (self : Mode → P Rs) : Nat → P Rs
  | 0 => fail
  | n+1 => do
    if ← opt (.p '+' ' ') then
      let t ← self .ty
      let r ← bounds self n
      return Rs.cons t r
    return Rs.nil

def step (self : Mode → P Rs) (m : Mode) : P Rs := fun ts => match m, ts with
  | .ty, .kw 23 :: r => (do let t ← self .ty; let b ← bounds self 20; return Rs.ty "dyn" (.cons t b)) r
  | m, ts => Bridge.step self m ts

def parse : Nat → Mode → P Rs
  | 0 => fun _ => .err
  | n+1 => step (parse n)

/-- One function, plain or `async`. -/
def method : P Rs := fun ts => match skipVis ts with
  | .kw 26 :: .kw 11 :: r => (do
      let f ← item (parse fuel)
      match f with
      | .fn n ps t b => return Rs.fn n ps (.ty "async" (.cons t .nil)) b
      | _ => fail) (.kw 11 :: r)
  | .kw 11 :: r => item (parse fuel) (.kw 11 :: r)
  | ts => .err ts

/-- The functions of an `impl`, up to its `}`. -/
def methods : Nat → P Rs
  | 0 => fail
  | n+1 => do
    if ← opt (.p '}' ' ') then return Rs.nil
    let f ← method
    let r ← methods n
    return Rs.cons f r

/-- `impl T<..> for S { .. }`, without parameters or `where`. -/
def implOf : P Rs := do
  eat (.kw 19)
  let t ← ident
  eat (.p '<' ' ')
  let as ← parse fuel (.tys '>')
  eat (.kw 6)
  let s ← ident
  eat (.p '{' ' ')
  let fs ← methods 100
  return Rs.struct ("impl " ++ t ++ " for " ++ s) fs as

/-- A function, an `impl`, or a `const`. -/
def anItem : P Rs := fun ts => match skipVis ts with
  | .kw 19 :: _ => implOf ts
  | .kw 14 :: _ => item (parse fuel) ts
  | _ => method ts

/-- Parse one item. `none` if anything is outside the fragment. -/
def parseItem (s : String) : Option Rs :=
  match lex (4 * fuel) false s.toList with
  | none => none
  | some ts => match anItem ts with
    | .ok r [] => some r
    | _ => none

open Lean Elab Command Term Meta in
/-- `wiring_item f "…"` adds `f.src`, its syntax tree `f` and `f.parses : parseItem f.src = some f`.
The proof is `rfl`, so the kernel runs the parser. -/
elab "wiring_item " id:ident s:str : command => do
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
    let some' := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Rs) (mkConst n)
    let opt := mkApp (mkConst ``Option [0]) (mkConst ``Rs)
    addDecl <| .thmDecl {
      name := n ++ `parses, levelParams := []
      type := mkApp3 (mkConst ``Eq [1]) opt (mkApp (mkConst ``parseItem) (mkConst (n ++ `src))) some'
      value := mkApp2 (mkConst ``Eq.refl [1]) opt some' }

end WiringProof
