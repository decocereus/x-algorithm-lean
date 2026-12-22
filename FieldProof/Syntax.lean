import NetworkProof.Syntax

/-!
The parser for the `hydrate` of a query hydrator. It is `NetworkProof.step` with one addition: `warn!(..)` is
`call (var "tracing::warn!") args`. The two files that write it have `use tracing::warn;`, which `checks/QueryFields.py`
confirms. `field_item f "…"` adds `f.src`, its tree `f` and `f.parses`.
-/
namespace FieldProof
open Bridge

def step (self : Mode → P Rs) (m : Mode) : P Rs := fun ts => match m, ts with
  | .unary _, .id "warn" :: .p '!' ' ' :: .p '(' ' ' :: r =>
    (do let es ← ServerProof.logArgs self 100; return Rs.call (.var "tracing::warn!") es) r
  | m, ts => NetworkProof.step self m ts

def parse : Nat → Mode → P Rs
  | 0 => fun _ => .err
  | n+1 => step (parse n)

/-- Parse one Rust function. An `async fn` is marked in its return type. `none` if anything is outside the fragment. -/
def parseItem (s : String) : Option Rs :=
  match lex (4 * fuel) false s.toList with
  | none => none
  | some ts =>
    let (async, ts) := match skipVis ts with
      | .kw 26 :: r => (true, r)
      | ts => (false, ts)
    match item (parse fuel) ts with
    | .ok (.fn n ps t b) [] => some (.fn n ps (if async then .ty "async" (.cons t .nil) else t) b)
    | _ => none

open Lean Elab Command Term Meta in
/-- The proof of `f.parses : parseItem f.src = some f` is `rfl`, so the kernel runs the parser. -/
elab "field_item " id:ident s:str : command => do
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

end FieldProof
