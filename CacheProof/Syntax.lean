import PathProof.Syntax

/-!
The parser for the writer and the reader of the post cache.

It is `PathProof.step` with three additions. `tracing::debug!(..)` is `call (var "tracing::debug!") args`. `warn!(..)` is
`call (var "tracing::warn!") args`; the file that writes it has `use tracing::warn;`, which `checks/PostCache.py` confirms.
And `move |..| e` is the closure without `move`: `CacheProof.eval` is stuck if a closure changes a variable around it, so a
copy and a borrow give the same. Two forms that `CacheProof.eval` would read wrongly have no tree (`plain`). `cache_item f "…"` adds `f.src`, its tree `f` and `f.parses`.
-/
namespace CacheProof
open Bridge

def step (self : Mode → P Rs) (m : Mode) : P Rs := fun ts => match m, ts with
  | .unary _, .id "tracing" :: .p ':' ':' :: .id "debug" :: .p '!' ' ' :: .p '(' ' ' :: r =>
    (do let es ← ServerProof.logArgs self 100; return Rs.call (.var "tracing::debug!") es) r
  | .unary _, .id "warn" :: .p '!' ' ' :: .p '(' ' ' :: r =>
    (do let es ← ServerProof.logArgs self 100; return Rs.call (.var "tracing::warn!") es) r
  | .unary ns, .kw 18 :: .p '|' x :: r => self (.unary ns) (.p '|' x :: r)
  | m, ts => PathProof.step self m ts

def parse : Nat → Mode → P Rs
  | 0 => fun _ => .err
  | n+1 => step (parse n)

/-- Whether a condition binds names. -/
def binds : Rs → Bool
  | .letc _ _ => true
  | .and a b => binds a || binds b
  | _ => false

/-- **What `CacheProof.eval` may be asked to read.** After a condition that binds names comes no `else`, which could read them. An `async` block (`inside`) changes
nothing by assignment, by `for` or by a method of `&mut self` that `eval` knows. All other constructors are looked through. -/
def plain (inside : Bool) : Rs → Bool
  | .ite c t e => (!binds c || e == .tup .nil) && plain inside c && plain inside t && plain inside e
  | .assign a b | .opAssign _ a b => !inside && plain inside a && plain inside b
  | .forE a b c => !inside && plain inside a && plain inside b && plain inside c
  | .mcall r m t as => !(inside && ["truncate", "extend", "extend_from_slice", "sort_by"].contains m) && plain inside r && plain inside t && plain inside as
  | .call f as => plain inside f && plain (inside || f == .var "async block") as
  | .bin _ a b | .and a b | .or a b | .index a b | .clos a b | .cast a b | .letc a b | .mtch a b | .range a b | .rep a b | .alt a b | .cons a b | .param a b
  | .const _ a b | .struct _ a b | .feature _ a b => plain inside a && plain inside b
  | .arm a b c | .fn _ a b c => plain inside a && plain inside b && plain inside c
  | .letS a b c d => plain inside a && plain inside b && plain inside c && plain inside d
  | .not a | .neg a | .addr a | .addrMut a | .deref a | .field a _ | .tryE a | .blk a | .semi a | .ret a | .init _ a | .tup a | .arr a | .ty _ a
  | .structDecl _ a => plain inside a
  | .nil | .int _ _ | .flt _ _ | .str _ | .bool _ | .var _ | .path _ | .brk | .cont | .wild | .bindMut _ => true

/-- The tree of a function or a constant. An `async fn` is marked in its return type. -/
def tree (ts : List Tok) : Option Rs :=
  let (async, ts) := match skipVis ts with
    | .kw 26 :: r => (true, r)
    | ts => (false, ts)
  match item (parse fuel) ts with
  | .ok (.fn n ps t b) [] => if plain false b then some (.fn n ps (if async then .ty "async" (.cons t .nil) else t) b) else none
  | .ok (.const n t e) [] => if async then none else some (.const n t e)
  | _ => none

/-- Parse one Rust function or constant. `none` if anything is outside the fragment. -/
def parseItem (s : String) : Option Rs :=
  match lex (4 * fuel) false s.toList with
  | none => none
  | some ts => tree ts

open Lean Elab Command Term Meta in
/-- The proof of `f.parses : parseItem f.src = some f` is `rfl`, so the kernel runs the parser. -/
elab "cache_item " id:ident s:str : command => do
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

end CacheProof
