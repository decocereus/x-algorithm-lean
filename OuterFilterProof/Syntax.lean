import Bridge.Syntax

/-!
The parser for the three feed filters of For You. It is `Bridge.step` with two additions.

| Rust | Tree |
| --- | --- |
| `while c { b }` and `while let p = e { b }`, as a statement | `call (var "while") [c, blk b]` |
| `a..=b` | `call (var "..=") [a, b]` |

`while` is a keyword and `..=` is no name, so no other Rust text gives these trees. `Bridge.accepts` describes the limits of `Bridge.eval`,
which is not used here. `OuterFilter.eval` is stuck on what it does not know, and each theorem about a run rules that out.
-/
namespace OuterFilter
open Bridge

def step (self : Mode → P Rs) : Mode → P Rs
  | .stmts, .kw 21 :: r =>
    (do let c ← self (.expr 1 true); let b ← self .block; let rest ← self .stmts
        return Rs.cons (.call (.var "while") (.cons c (.cons b .nil))) rest) r
  | .binr l p ns, .p '.' '=' :: r => if 2 < p then .ok l (.p '.' '=' :: r) else
    (do let h ← self (.expr 3 ns); return Rs.call (.var "..=") (.cons l (.cons h .nil))) r
  | m, ts => Bridge.step self m ts

def parse : Nat → Mode → P Rs
  | 0 => fun _ => .err
  | n+1 => step (parse n)

/-- Parse one Rust function. `none` if anything is outside the fragment. -/
def parseItem (s : String) : Option Rs :=
  match lex (4 * fuel) false s.toList with
  | none => none
  | some ts => match item (parse fuel) ts with
    | .ok (.fn n ps t b) [] => some (.fn n ps t b)
    | _ => none

open Lean Elab Command Term Meta in
/-- `feed_item f "…"` adds `f.src`, its syntax tree `f` and `f.parses : parseItem f.src = some f`. The proof is `rfl`, so the
kernel runs the parser. -/
elab "feed_item " id:ident s:str : command => do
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

end OuterFilter
