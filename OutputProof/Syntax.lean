import ServerProof.Syntax

/-!
The parser for `candidates_to_scored_posts` and `home-mixer/util/urt/`. It is `ServerProof.step` with three additions.

| Rust | Tree |
| --- | --- |
| `format!("a-{}-{B}-{:x}", e, f)` | `call (var "format!")` on the pieces `str "a-"`, `init "" e`, `str "-"`, `init "" B`, `str "-"`, `init "x" f` |
| `warn!(..)` | `call (var "warn!") nil`. `prompt_marshaller.rs`, which writes it, has `use tracing::warn;`. |
| `'c'` | the string `"c"`. The text only gives characters to `trim_start_matches` and `replace`, where both mean the same. |

A format string with any other kind of hole, or with too few or too many arguments, is refused. So is `warn!` with
anything but one string, because an argument could have an effect.
-/
namespace OutputProof
open Bridge

/-- `'c'` becomes `"c"`. A lifetime has no quote after one character and stays. -/
def quotes : List Char → List Char
  | '\'' :: c :: '\'' :: r => if c = '\\' ∨ c = '"' then '\'' :: c :: '\'' :: quotes r else '"' :: c :: '"' :: quotes r
  | c :: r => c :: quotes r
  | [] => []

def literal (s : List Char) (r : List Rs) : List Rs := if s.isEmpty then r else .str (String.ofList s.reverse) :: r

/-- The pieces of a format string. `lit` is the text read since the last hole, backwards. An empty hole is `wild`. -/
def pieces : Nat → List Char → List Char → Option (List Rs)
  | 0, _, _ => none
  | _+1, lit, [] => some (literal lit [])
  | n+1, lit, '{' :: r =>
    let (name, r) := spanC (fun c => isIdChar c || c == ':') [] r
    match r with
    | '}' :: r => do
      let rest ← pieces n [] r
      let hole ← (if name = [] then some (Rs.init "" .wild) else if name = [':', 'x'] then some (.init "x" .wild)
        else if name.contains ':' then none
        else some (.init "" (if isUpper (String.ofList name) then .path (String.ofList name) else .var (String.ofList name))))
      return literal lit (hole :: rest)
    | _ => none
  | _+1, _, '}' :: _ => none
  | n+1, lit, c :: r => pieces n (c :: lit) r

/-- Put the arguments into the empty holes. -/
def fill : List Rs → Rs → Option Rs
  | [], .nil => some .nil
  | .init k .wild :: ps, .cons a as => (fill ps as).map (.cons (.init k a))
  | .init _ .wild :: _, _ => none
  | p :: ps, as => (fill ps as).map (.cons p)
  | [], _ => none

def step (self : Mode → P Rs) (m : Mode) : P Rs := fun ts => match m, ts with
  | .unary _, .id "format" :: .p '!' ' ' :: .p '(' ' ' :: .str s :: r =>
    (do let _ ← opt (.p ',' ' ')
        let as ← self (.exprs ')')
        match (pieces 200 [] s.toList).bind (fill · as) with
        | some ps => return Rs.call (.var "format!") ps
        | none => fail) r
  | .unary _, .id "format" :: .p '!' ' ' :: _ => .err ts
  | .unary _, .id "warn" :: .p '!' ' ' :: .p '(' ' ' :: .str _ :: .p ')' ' ' :: r => .ok (.call (.var "warn!") .nil) r
  | m, ts => ServerProof.step self m ts

def parse : Nat → Mode → P Rs
  | 0 => fun _ => .err
  | n+1 => step (parse n)

/-- Parse one Rust function or constant. `none` if anything is outside the fragment. -/
def parseItem (s : String) : Option Rs :=
  match lex (4 * fuel) false (quotes s.toList) with
  | none => none
  | some ts => match item (parse fuel) ts with
    | .ok (.fn n ps t b) [] => some (.fn n ps t b)
    | .ok (.const n t e) [] => some (.const n t e)
    | _ => none

open Lean Elab Command Term Meta in
/-- `output_item f "…"` adds `f.src`, its syntax tree `f` and `f.parses : parseItem f.src = some f`.
The proof is `rfl`, so the kernel runs the parser. -/
elab "output_item " id:ident s:str : command => do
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

end OutputProof
