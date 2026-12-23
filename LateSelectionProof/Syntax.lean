import TopKProof.Syntax

/-!
`TopKProof.parseItem` with one more form, for `Filter::run`: a `format!` template may have a precision, as in `{:.3}`. The call is read like the
others, as a call of `format!`, and `Bridge.eval` is stuck on it unless a context says what it is. All restrictions are those of
`TopKProof.parseItem`.
-/
namespace LateSelectionProof
open Bridge

/-- Every brace is part of `{}` or of `{:.n}` for a digit `n`. -/
def numberTemplate : List Char → Bool
  | '{' :: '}' :: r => numberTemplate r
  | '{' :: ':' :: '.' :: d :: '}' :: r => d.isDigit && numberTemplate r
  | c :: r => c != '{' && c != '}' && numberTemplate r
  | [] => true

def step (self : Mode → P Rs) (m : Mode) : P Rs := fun ts => match m, ts with
  | .unary _, .id "format" :: .p '!' ' ' :: .p '(' ' ' :: r =>
    (do let as ← self (.exprs ')')
        match as with
        | .cons (.str t) _ =>
          if numberTemplate t.toList then self (.post (.call (.var "format!") as)) else fail
        | _ => fail) r
  | m, ts => TopKProof.step self m ts

def parse : Nat → Mode → P Rs
  | 0 => fun _ => .err
  | n+1 => step (parse n)

/-- Parse one Rust function. `none` if anything is outside the fragment. -/
def parseItem (s : String) : Option Rs :=
  match lex (4 * fuel) false s.toList with
  | none => none
  | some ts => match item (parse fuel) ts with
    | .ok r [] => if SelectorProof.quietClosures r && accepts (TopKProof.shown r) then some r else none
    | _ => none

open Lean Elab Command Term Meta in
/-- `late_item f "…"` adds `f.src`, its syntax tree `f` and `f.parses : parseItem f.src = some f`. The proof is `rfl`, so the kernel runs the parser. -/
elab "late_item " id:ident s:str : command => do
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

end LateSelectionProof
