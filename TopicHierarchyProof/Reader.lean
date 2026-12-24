import TopicHydrationProof.Reader

/-!
# The reader for `TopicIdExpansion`

`hierarchy_item` reads one function and `hierarchy_items` reads several items, both with the grammar of `Bridge`. They add no syntax. `Bridge.eval` has no meaning for two
forms of these texts, and `Bridge` keeps a constant under its bare name. So `norm` rewrites three things, and the theorems run the rewritten tree:

| Rust | Read as |
| --- | --- |
| the arm `Self::A \| Self::B => b` | the arm `it' if it' == Self::A \|\| it' == Self::B => b`. No name in Rust is `it'` |
| `for p in s` where the parameter `s` has the type `&HashSet<..>` | `for p in s.visited'()`. `Context.lean` gives the members in an arbitrary order |
| `const A: i64 = 1;` in the `impl` block | the constant `Self::A` |

The first is right because every matched value is an `i64` and every name is a constant of that type: `constants_shape` in `Shape.lean` proves it for the names, and
`checks/TopicHierarchy.py` compares the signatures. A pattern with anything else in it is left alone, and then `Bridge.eval` is stuck on it. The second is done only if the
body binds the name of the parameter nowhere. A `for` over any other set stays stuck.

`Bridge.accepts` checks the rewritten tree. It refuses `Self::A`, because it cannot look it up. Here a context gives every such name a value, so the check sees `Own::A`. The
theorems do not run that change.

**Trusted here:** that these rewrites keep the meaning. The parser itself is not trusted to agree with a printed tree: `f.parses` is checked by the kernel, which runs it.
-/
namespace TopicHierarchy
open Bridge
open TopKProof (rewrite)

/-! ## Rewriting -/

/-- The test for a pattern of constants `Self::A | Self::B | ..`. `none` for any other pattern. -/
def guardOf : Rs → Option Rs
  | .path p => if okPath p then none else some (.bin "==" (.var "it'") (.path p))
  | .alt a b => match guardOf a, guardOf b with
    | some x, some y => some (.or x y)
    | _, _ => none
  | _ => none

def constantArm : Rs → Rs
  | .arm p .nil b => match guardOf p with
    | some g => .arm (.var "it'") g b
    | none => .arm p .nil b
  | r => r

def isSetRef : Rs → Bool
  | .addr (.ty n _) => n == "HashSet"
  | _ => false

/-- `for p in x`, where `x` is one of `xs`. -/
def visit (xs : List String) : Rs → Rs
  | .forE p (.var x) b => .forE p (if xs.contains x then .mcall (.var x) "visited'" .nil .nil else .var x) b
  | r => r

/-- The parameters that are borrowed sets, without those whose name is bound again. -/
def setParams (ps b : Rs) : List String := (namesOf isSetRef ps).filter fun x => !((binders b).map (·.1)).contains x

def norm : Rs → Rs
  | .fn n ps t b => .fn n ps t (rewrite (visit (setParams ps b)) (rewrite constantArm b))
  | .const n t e => .const ("Self" ++ "::" ++ n) t e
  | .cons a b => .cons (norm a) (norm b)
  | r => r

/-! ## The check -/

/-- The tree, if `Bridge.accepts` allows it with `Own::A` for `Self::A`. -/
def checked (r : Rs) : Option Rs := if accepts (rewrite TopicHydration.ownPath r) then some r else none

/-- Parse one Rust function. `none` if anything is outside the fragment. -/
def parseItem (s : String) : Option Rs :=
  match lex (4 * fuel) false s.toList with
  | none => none
  | some ts => match item (parse fuel) ts with
    | .ok r [] => checked (norm r)
    | _ => none

/-- Parse Rust items that follow each other. -/
def parseItems (s : String) : Option Rs :=
  match lex (4 * fuel) false s.toList with
  | none => none
  | some ts => match items (parse fuel) 1000 ts with
    | .ok r [] => checked (norm r)
    | _ => none

open Lean Elab Command Term Meta in
/-- Adds `f.src`, its syntax tree `f`, and `f.parses`: the parser gives `f` for `f.src`. The proof is `rfl`, so the kernel runs the parser. -/
def addText (id : Name) (src : String) (many : Bool) : CommandElabM Unit := do
  let some r := (if many then parseItems src else parseItem src) | throwError "{id}: outside the Rust fragment"
  let n := (← getCurrNamespace) ++ id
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
    let read := mkConst (if many then ``parseItems else ``parseItem)
    addDecl <| .thmDecl {
      name := n ++ `parses, levelParams := []
      type := mkApp3 (mkConst ``Eq [1]) opt (mkApp read (mkConst (n ++ `src))) some'
      value := mkApp2 (mkConst ``Eq.refl [1]) opt some' }

open Lean Elab Command in
elab "hierarchy_item " id:ident s:str : command => addText id.getId s.getString false
open Lean Elab Command in
elab "hierarchy_items " id:ident s:str : command => addText id.getId s.getString true

end TopicHierarchy
