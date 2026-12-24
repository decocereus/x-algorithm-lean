import Bridge.Syntax
import TopKProof.Syntax

/-!
# The reader for the holdout, muted-keyword and engagement filters

`missing_item` reads an item with the grammar of `Bridge`. It adds no syntax. Two things differ from `Bridge.parseItem`.

**Variants without data.** `Bridge.eval` knows the variants of a fixed list of enums. The variants in `plain` are not among them. Each of their enums derives `PartialEq` and
none of its variants has data, so a variant is no more than its name. The reader puts the name there as a string, in expressions and in patterns. Two such strings are equal
exactly if the variants are.

**What the check sees.** `Bridge.accepts` refuses two things that these texts need. As in `TopKProof`, only the check sees them changed. The tree that `parses` states, and that
the theorems run, has them as written.

* A constant `Self::X`. `Bridge.eval` is stuck on it unless a context defines `Self::X`, so a theorem has to say what it is.
* A method that `Bridge` does not know, called inside a lazy closure on a variable `x` from outside, because it could take `&mut self`. If `x` is bound once, by
  `let x = Arc::clone(..);` without `mut`, Rust allows only `&self` methods on what it points to. The check sees `x.get(..)`. This does not see interior mutability. A context that
  defines the method has to be right about that, as for every method.
-/
namespace FilterMissing
open Bridge

/-- The variants that become strings. -/
def plain : List String :=
  ["PostKind::Original", "PostKind::Reply", "PostKind::Retweet",
   "Metric::Fav", "Metric::Reply", "Metric::Repost", "Metric::Quote", "Metric::Engagement", "Metric::View", "Metric::Report", "Metric::NotInterested",
   "Mode::Count", "Mode::PerView", "Mode::PerFav"]

/-- In a pattern. -/
def namedPat : Rs → Rs
  | .path p => if plain.contains p then .str p else .path p
  | .cons a b => .cons (namedPat a) (namedPat b)
  | .alt a b => .alt (namedPat a) (namedPat b)
  | .tup a => .tup (namedPat a)
  | .call f a => .call f (namedPat a)
  | r => r

/-- In a function. -/
def named : Rs → Rs := TopKProof.rewrite fun
  | .path p => if plain.contains p then .str p else .path p
  | .arm p g b => .arm (namedPat p) g b
  | .letc p e => .letc (namedPat p) e
  | r => r

/-- Names bound by `let x = Arc::clone(..);`. -/
def arcs (b : Rs) : List String := gather (fun
  | .letS (.var x) .nil (.call (.var f) as) .nil => if f == "Arc::clone" && quiet as then [x] else []
  | _ => []) b

/-- `Self::X` without its `Self::`. -/
def ownName (p : String) : String := if okPath p then p else String.ofList (p.toList.drop 6)

/-- What `Bridge.accepts` is shown. -/
def shown : Rs → Rs
  | .fn n ps t b =>
    let bound := (binders b).map (·.1)
    let params := namesOf (fun _ => true) ps
    let held := (arcs b).filter fun x => (bound.filter (· == x)).length == 1 && !params.contains x
    .fn n ps t (TopKProof.rewrite (fun
      | .path p => .path (ownName p)
      | .mcall (.var x) m ts as => .mcall (.var x) (if held.contains x && !libName m then "get" else m) ts as
      | r => r) b)
  | r => r

/-- Parse one Rust item. `none` if anything is outside the fragment. -/
def parseItem (s : String) : Option Rs :=
  match lex (4 * fuel) false s.toList with
  | none => none
  | some ts => match item (parse fuel) ts with
    | .ok r [] => if accepts (shown (named r)) then some (named r) else none
    | _ => none

open Lean Elab Command Term Meta in
/-- `missing_item f "…"` adds `f.src`, its syntax tree `f` and `f.parses : parseItem f.src = some f`. The proof is `rfl`, so the kernel runs the parser. -/
elab "missing_item " id:ident s:str : command => do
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

end FilterMissing
