import OutcomeProof.Syntax

/-!
The parser for `vm-ranker/scoring/mod.rs` and the request handler in `vm-ranker/ranker_service.rs`.

It is `OutcomeProof.step` with these additions.

| Rust | Tree |
| --- | --- |
| `move \|\| e` | `call (var "move") [closure]` |
| `debug!(..)` | `call (var "tracing::debug!") args`, as for the other log macros |
| `struct S;` as a statement | `structDecl "S" nil` |
| `impl Drop for S { fn .. }` as a statement | `call (var "impl Drop") [path "S", fn ..]` |

`log::error!`, `log::warn!`, `log::info!` and `log::debug!` are imported by the two files, which `checks/RankReplyPath.py` confirms. They get the
trees of the `tracing` macros of the same name.

`ReplyPathProof.eval` is stuck on whatever it does not know, and every theorem about a run rules `stuck` out.
`reply_item f "…"` adds `f.src`, its tree `f` and `f.parses`, which the kernel checks by running the parser.
-/
namespace ReplyPathProof
open Bridge

def step (self : Mode → P Rs) (m : Mode) : P Rs := fun ts => match m, ts with
  | .unary ns, .kw 18 :: r => (do let e ← self (.unary ns); return Rs.call (.var "move") (.cons e .nil)) r
  | .unary _, .id "debug" :: .p '!' ' ' :: .p '(' ' ' :: r =>
    (do let es ← ServerProof.logArgs self 100; return Rs.call (.var "tracing::debug!") es) r
  | .stmts, .kw 15 :: .id s :: .p ';' ' ' :: r => (do let t ← self .stmts; return Rs.cons (.structDecl s .nil) t) r
  | .stmts, .kw 19 :: .id "Drop" :: .kw 6 :: .id s :: .p '{' ' ' :: r =>
    (do let f ← item self; eat (.p '}' ' '); let t ← self .stmts
        return Rs.cons (.call (.var "impl Drop") (.cons (.path s) (.cons f .nil))) t) r
  | m, ts => OutcomeProof.step self m ts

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
/-- The proof of `f.parses : parseItem f.src = some f` is `rfl`, so the kernel runs the parser. -/
elab "reply_item " id:ident s:str : command => do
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

end ReplyPathProof
