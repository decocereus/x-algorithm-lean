import HandlerProof.Syntax

/-!
The parser for `home-mixer/sources/scored_posts_source.rs` and `Source::run` of the candidate-pipeline crate. It is
`HandlerProof.step` with one addition: `error!(..)` is `call (var "tracing::error!") args`. The file that writes it has
`use tracing::error;`, which `checks/ForYouPath.py` confirms.
-/
namespace PathProof
open Bridge

def step (self : Mode → P Rs) (m : Mode) : P Rs := fun ts => match m, ts with
  | .unary _, .id "error" :: .p '!' ' ' :: .p '(' ' ' :: r =>
    (do let es ← ServerProof.logArgs self 100; return Rs.call (.var "tracing::error!") es) r
  | m, ts => HandlerProof.step self m ts

def parse : Nat → Mode → P Rs
  | 0 => fun _ => .err
  | n+1 => step (parse n)

/-- The tree of a function. An `async fn` is marked in its return type. -/
def tree (ts : List Tok) : Option Rs :=
  let (async, ts) := match skipVis ts with
    | .kw 26 :: r => (true, r)
    | ts => (false, ts)
  match item (parse fuel) ts with
  | .ok (.fn n ps t b) [] => some (.fn n ps (if async then .ty "async" (.cons t .nil) else t) b)
  | _ => none

/-- Parse one Rust function. `none` if anything is outside the fragment. -/
def parseItem (s : String) : Option Rs :=
  match lex (4 * fuel) false s.toList with
  | none => none
  | some ts => tree ts

open Lean Elab Command Term Meta in
/-- `path_item f "…"` adds `f.src`, its syntax tree `f` and `f.parses : parseItem f.src = some f`.
The proof is `rfl`, so the kernel runs the parser. -/
elab "path_item " id:ident s:str : command => do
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

end PathProof
