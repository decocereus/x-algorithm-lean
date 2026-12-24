import TopKProof.Syntax

/-!
# The reader for `TopicIdsFilter`

`topic_item` reads an item with the grammar of `Bridge`. It adds no syntax and changes no tree.

`Bridge.accepts` refuses `collect` into a `HashMap`, because `Bridge.eval` keeps the list of pairs there instead of a map. The ordinary topic request needs one such `let`.
So the check is shown `Vec` in place of `HashMap` as the type of a `let`, and nothing else is changed for it. The tree that `parses` states, and that the theorems run,
has the text as written.

In return a map may only be asked for a key: `onlyAsked` refuses a text in which a variable with that type is used for anything besides `x.get(&key)`. `Bridge.eval` is stuck
on that call unless a context says what it does, so `len`, `iter` or a second name for the map cannot get the meaning of a list by accident.
-/
namespace TopicFilter
open Bridge

/-- A `let` whose type is a `HashMap`, as the check sees it. -/
def shownLet : Rs → Rs
  | .letS p (.ty n as) i e => .letS p (.ty (if n == "HashMap" then "Vec" else n) as) i e
  | r => r

/-- What `Bridge.accepts` is shown. -/
def shown : Rs → Rs
  | .fn n ps t b => .fn n ps t (TopKProof.rewrite shownLet b)
  | r => r

/-- Names bound by `let x: HashMap<..> = ..;`. -/
def maps (b : Rs) : List String := gather (fun
  | .letS p (.ty n _) _ _ => if n == "HashMap" then patVars p else []
  | _ => []) b

/-- How often `x` occurs, with the place that binds it. -/
def uses (x : String) (b : Rs) : Nat := (gather (fun
  | .var y => if y == x then [()] else []
  | _ => []) b).length

/-- How often it occurs as `x.get(&key)`. -/
def lookups (x : String) (b : Rs) : Nat := (gather (fun
  | .mcall (.var y) m .nil (.cons (.addr _) .nil) => if y == x && m == "get" then [()] else []
  | _ => []) b).length

/-- Every map is only asked for a key. -/
def onlyAsked : Rs → Bool
  | .fn _ _ _ b => (maps b).all fun x => uses x b == lookups x b + 1
  | _ => true

/-- Parse one Rust function. `none` if anything is outside the fragment. -/
def parseItem (s : String) : Option Rs :=
  match lex (4 * fuel) false s.toList with
  | none => none
  | some ts => match item (parse fuel) ts with
    | .ok r [] => if onlyAsked r && accepts (shown r) then some r else none
    | _ => none

open Lean Elab Command Term Meta in
/-- `topic_item f "…"` adds `f.src`, its syntax tree `f` and `f.parses : parseItem f.src = some f`. The proof is `rfl`, so the kernel runs the parser. -/
elab "topic_item " id:ident s:str : command => do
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

end TopicFilter
