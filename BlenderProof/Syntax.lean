import Bridge.Syntax

/-!
The parser for the For You blender. It is `Bridge.step` with these additions.

| Rust | Tree |
| --- | --- |
| `while c { b }` and `while let p = e { b }`, as a statement | `call (var "while") [c, blk b]` |
| `a..=b` and `..=b` | `call (var "..=") [a, b]`, where a missing `a` is `0` |
| the pattern `Name { f, g: p, .. }` | `struct Name [init f (var f), init g p] nil` |
| the pattern `..` in a slice | `path ".."` |
| `matches!(e, p if g)` | a `match` with a guard |
| a number as a generic argument, as in `as_chunks::<2>` | `ty "2" nil` |

`while` is a keyword and `..=` is no name, so no other Rust text gives these trees. `Bridge.accepts` describes the limits of
`Bridge.eval`, which is not used here. `BlenderProof.step` is stuck on what it does not know.
-/
namespace BlenderProof
open Bridge

/-- The rest of a pattern `Name { … }`, after the brace. -/
def fieldPats (self : Mode → P Rs) : Nat → P Rs
  | 0 => fail
  | n+1 => fun ts => match ts with
    | .p '}' ' ' :: r => .ok .nil r
    | .p '.' '.' :: .p '}' ' ' :: r => .ok .nil r
    | .p ',' ' ' :: r => fieldPats self n r
    | .id f :: .p ':' ' ' :: r => (do let p ← self .pat; let ps ← fieldPats self n; return Rs.cons (.init f p) ps) r
    | .id f :: r => (do let ps ← fieldPats self n; return Rs.cons (.init f (.var f)) ps) r
    | ts => .err ts

def grammar (self : Mode → P Rs) : Mode → P Rs
  | .stmts, .kw 21 :: r =>
    (do let c ← self (.expr 1 true); let b ← self .block; let rest ← self .stmts
        return Rs.cons (.call (.var "while") (.cons c (.cons b .nil))) rest) r
  | .binr l p ns, .p '.' '=' :: r => if 2 < p then .ok l (.p '.' '=' :: r) else
    (do let h ← self (.expr 3 ns); return Rs.call (.var "..=") (.cons l (.cons h .nil))) r
  | .expr _ ns, .p '.' '=' :: r => (do let h ← self (.expr 3 ns); return Rs.call (.var "..=") (.cons (.int 0 "") (.cons h .nil))) r
  | .ty, .int n _ :: r => .ok (.ty (toString n) .nil) r
  | .patAlt .nil, .p '.' '.' :: r => .ok (.path "..") r
  | .patAlt .nil, .id x :: r => if x = "_" then .ok .wild r else match pathTail 8 none x r with
    | .ok p (.p '{' ' ' :: r) => (do let fs ← fieldPats self 100; return Rs.struct p.1 fs .nil) r
    | _ => Bridge.step self (.patAlt .nil) (.id x :: r)
  | .unary _, .id "matches" :: .p '!' ' ' :: r =>
    (do eat (.p '(' ' '); let e ← self (.expr 1 false); eat (.p ',' ' '); let p ← self .pat
        let g ← (do if ← opt (.kw 3) then self (.expr 1 false) else return Rs.nil)
        let _ ← opt (.p ',' ' '); eat (.p ')' ' ')
        return Rs.mtch e (.cons (.arm p g (.bool true)) (.cons (.arm .wild .nil (.bool false)) .nil))) r
  | m, ts => Bridge.step self m ts

def parse : Nat → Mode → P Rs
  | 0 => fun _ => .err
  | n+1 => grammar (parse n)

/-- Parse one Rust function or constant. `none` if anything is outside the fragment. -/
def parseItem (s : String) : Option Rs :=
  match lex (4 * fuel) false s.toList with
  | none => none
  | some ts => match item (parse fuel) ts with
    | .ok (.fn n ps t b) [] => some (.fn n ps t b)
    | .ok (.const n t e) [] => some (.const n t e)
    | _ => none

/-- What stopped the parser. For messages only. -/
def whyNot (s : String) : String :=
  match lex (4 * fuel) false s.toList with
  | none => "lexer"
  | some ts => match item (parse fuel) ts with
    | .ok _ ts | .err ts => s!"at {repr (ts.take 12)}"

open Lean Elab Command Term Meta in
/-- `blender_item f "…"` adds `f.src`, its syntax tree `f` and `f.parses : parseItem f.src = some f`. The proof is `rfl`, so the
kernel runs the parser. -/
elab "blender_item " id:ident s:str : command => do
  let src := s.getString
  let some r := parseItem src | throwError "{id}: outside the Rust fragment, {whyNot src}"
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

end BlenderProof
