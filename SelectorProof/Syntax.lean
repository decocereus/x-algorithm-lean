import Bridge.Syntax

/-!
`Bridge.parseItem` with two additions that `Selector::sort` needs: `while`, and calls of `self.score`
inside a closure.

`Bridge.Syntax` has no `while`. The parser here is `Bridge.step` with one added case. The Rust Reference defines

    while c { b }   as   loop { if c { b } else { break } }

The evaluator has no unbounded loop, so the tree is that of

    for true in while() { if c { b } else { break } }

`while` is a keyword and never lexes as an identifier. No program can therefore write this tree
itself, and `Bridge.eval` is stuck on it unless a context says what `while` is. `SelectorProof.Link.ctx`
gives it as many `true` as there is fuel and then one `false`. The pattern `true` refuses `false`, so
a loop that runs out of fuel is stuck and never counts as finished.

A `while` is accepted only as the last thing in its block, so nothing can be read as part of it that
Rust would read as a new statement.

`Bridge.accepts` then checks the whole tree, but sees two names changed.

* It refuses a method it does not know inside the closure of `map` or `sort_by`, because the method
  could take `&mut self`. `self.score` is such a call. In an item that takes `&self`, Rust refuses a
  call of a `&mut self` method on `self`, so this one only borrows. The check sees it as `self.get`, a
  library method that only borrows. In any other item it stays unknown.
* It does not know `sort_unstable_by`. The check sees it as `sort_by`, so the same rules hold for its
  closure.

`Bridge.isPure` does not know that `swap` and `sort_unstable_by` write. A closure that calls either would
count as having no side effect, and the effect would be lost. `quietClosures` refuses such an item.
-/
namespace SelectorProof
open Bridge

/-- `while c b`, where `b` is a block. -/
def whileTree (c b : Rs) : Rs :=
  .forE (.bool true) (.call (.var "while") .nil)
    (.blk (.cons (.ite c b (.blk (.cons .brk .nil))) .nil))

def step (self : Mode → P Rs) (m : Mode) : P Rs := fun ts => match m, ts with
  | .unary _, .kw 21 :: r =>
    (do let c ← self (.expr 1 true)
        let b ← self .block
        if ← peek (.p '}' ' ') then return whileTree c b
        fail) r
  | m, ts => Bridge.step self m ts

def parse : Nat → Mode → P Rs
  | 0 => fun _ => .err
  | n+1 => step (parse n)

/-- `self.score` renamed to `self.get`, which `accepts` knows to write nothing. -/
def scoreReads : List Tok → List Tok
  | .id x :: .p '.' ' ' :: .id m :: ts =>
    .id x :: .p '.' ' ' :: .id (if x = "self" && m = "score" then "get" else m) :: scoreReads ts
  | t :: ts => t :: scoreReads ts
  | [] => []

/-- `.sort_unstable_by` renamed to `.sort_by`, whose closure `accepts` knows to restrict. -/
def sortReads : List Tok → List Tok
  | .p '.' ' ' :: .id m :: ts =>
    .p '.' ' ' :: .id (if m = "sort_unstable_by" then "sort_by" else m) :: sortReads ts
  | t :: ts => t :: sortReads ts
  | [] => []

/-- The tree of a whole item. -/
def tree (ts : List Tok) : Option Rs :=
  match item (parse fuel) ts with
  | .ok r [] => some r
  | _ => none

/-- An item that takes `&self`. -/
def sharesSelf : Rs → Bool
  | .fn _ (.cons (.param (.var "self") (.addr _)) _) _ _ => true
  | _ => false

/-- No closure calls a method that writes and that `Bridge.isPure` does not know. -/
def quietClosures : Rs → Bool
  | .fn _ _ _ b => (gather (fun
    | .clos _ e => gather (fun
      | .mcall _ m _ _ => if m = "swap" || m = "sort_unstable_by" then [()] else []
      | _ => []) e
    | _ => []) b).isEmpty
  | _ => false

/-- Parse one Rust function. `none` if anything is outside the fragment. -/
def parseItem (s : String) : Option Rs :=
  match lex (4 * fuel) false s.toList with
  | none => none
  | some ts => match tree ts with
    | none => none
    | some r =>
      let seen := sortReads (if sharesSelf r then scoreReads ts else ts)
      if quietClosures r && (tree seen).any accepts then some r else none

open Lean Elab Command Term Meta in
/-- `selector_item f "…"` adds `f.src`, its syntax tree `f` and `f.parses : parseItem f.src = some f`.
The proof is `rfl`, so the kernel runs the parser. -/
elab "selector_item " id:ident s:str : command => do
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

end SelectorProof
