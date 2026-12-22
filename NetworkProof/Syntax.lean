import PathProof.Syntax

/-!
The parser for the `update` of a query hydrator. It is `PathProof.step` with one addition: `a |= b` is
`opAssign "|" a b`. `flag_item f "…"` adds `f.src`, its tree `f` and `f.parses`.
-/
namespace NetworkProof
open Bridge

def step (self : Mode → P Rs) (m : Mode) : P Rs := fun ts => match m, ts with
  | .binr l p ns, .p '|' ' ' :: .p '=' ' ' :: r =>
    if 1 < p then .ok l ts else (do let b ← self (.expr 1 ns); return Rs.opAssign "|" l b) r
  | m, ts => PathProof.step self m ts

def parse : Nat → Mode → P Rs
  | 0 => fun _ => .err
  | n+1 => step (parse n)

/-- Parse one Rust function without `async`. `none` if anything is outside the fragment. -/
def parseItem (s : String) : Option Rs :=
  match lex (4 * fuel) false s.toList with
  | none => none
  | some ts => match item (parse fuel) (skipVis ts) with
    | .ok (.fn n ps t b) [] => some (.fn n ps t b)
    | _ => none

open Lean Elab Command Term Meta in
/-- The proof of `f.parses : parseItem f.src = some f` is `rfl`, so the kernel runs the parser. -/
elab "flag_item " id:ident s:str : command => do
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
    let opt := mkApp (mkConst ``Option [0]) (mkConst ``Rs)
    addDecl <| .thmDecl {
      name := n ++ `parses, levelParams := []
      type := mkApp3 (mkConst ``Eq [1]) opt (mkApp (mkConst ``parseItem) (mkConst (n ++ `src))) some'
      value := mkApp2 (mkConst ``Eq.refl [1]) opt some' }

end NetworkProof
