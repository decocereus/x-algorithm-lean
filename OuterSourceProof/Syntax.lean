import HandlerProof.Syntax

/-!
The parser for the seven sources of For You that are not `ScoredPostsSource`, and for the helpers that they call. It is `HandlerProof.step` with
three additions.

| Rust | Tree |
| --- | --- |
| `async move { b }` | `call (var "async block") (blk b)`, as `async { b }` in `ServerProof.step` |
| `warn!(..)` | that of `tracing::warn!(..)`. The files that write it have `use tracing::warn;`, which `checks/OuterSources.py` confirms |
| `E::V { f, .. }` as a pattern | `struct "E::V"` with one `init` per field. With `..` the last part is `wild` |

`Bridge.accepts` describes the limits of `Bridge.eval`, which is not used here. `OuterSource.eval` is stuck on what it does not know, and each theorem
about a run rules that out.
-/
namespace OuterSource
open Bridge

/-- The fields of a struct pattern, after `{`, and whether it ends with `..`. -/
def patFields (self : Mode → P Rs) : Nat → P (Rs × Bool)
  | 0 => fail
  | n+1 => do
    if ← opt (.p '}' ' ') then return (.nil, false)
    if ← opt (.p '.' '.') then eat (.p '}' ' '); return (.nil, true)
    let f ← ident
    let p ← (do if ← opt (.p ':' ' ') then self .pat else return Rs.var f)
    if ← opt (.p ',' ' ') then
      let (r, more) ← patFields self n
      return (.cons (.init f p) r, more)
    eat (.p '}' ' ')
    return (.cons (.init f p) .nil, false)

def step (self : Mode → P Rs) (m : Mode) : P Rs := fun ts => match m, ts with
  | .unary _, .kw 26 :: .kw 18 :: .p '{' ' ' :: r => (do let b ← self .stmts; return Rs.call (.var "async block") (.blk b)) r
  | .unary _, .id "warn" :: .p '!' ' ' :: .p '(' ' ' :: r =>
    (do let es ← ServerProof.logArgs self 100; return Rs.call (.var "tracing::warn!") es) r
  | .patAlt .nil, .id s :: .p ':' ':' :: .id t :: .p '{' ' ' :: r =>
    (do let (fs, more) ← patFields self 100; return Rs.struct (s ++ "::" ++ t) fs (if more then .wild else .nil)) r
  | m, ts => HandlerProof.step self m ts

def parse : Nat → Mode → P Rs
  | 0 => fun _ => .err
  | n+1 => step (parse n)

/-- The tree of a function or a constant. An `async fn` is marked in its return type. -/
def tree (ts : List Tok) : Option Rs :=
  let (async, ts) := match skipVis ts with
    | .kw 26 :: r => (true, r)
    | ts => (false, ts)
  match item (parse fuel) ts with
  | .ok (.fn n ps t b) [] => some (.fn n ps (if async then .ty "async" (.cons t .nil) else t) b)
  | .ok (.const n t e) [] => if async then none else some (.const n t e)
  | _ => none

/-- Parse one Rust function or constant. `none` if anything is outside the fragment. -/
def parseItem (s : String) : Option Rs :=
  match lex (4 * fuel) false s.toList with
  | none => none
  | some ts => tree ts

open Lean Elab Command Term Meta in
/-- `source_item f "…"` adds `f.src`, its syntax tree `f` and `f.parses : parseItem f.src = some f`. The proof is `rfl`, so the
kernel runs the parser. -/
elab "source_item " id:ident s:str : command => do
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

end OuterSource
