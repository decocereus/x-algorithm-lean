import PathProof.Syntax

/-!
The parser for `home-mixer/scorers/vm_ranker.rs` and `candidate-pipeline/scorer.rs`.

It is `PathProof.step` with four additions.

| Rust | Tree |
| --- | --- |
| `a \|= b` | `opAssign "\|" a b` |
| `name = ?e` as an argument of a logging macro | `init name e` |
| `warn!(..)` | that of `tracing::warn!(..)`. `scorer.rs` has `use tracing::warn;`, which `checks/RankerOutcome.py` confirms |
| `f32` as a type | as for any other type |

`OutcomeProof.eval` is stuck on whatever it does not know, and every theorem about a run rules `stuck` out. The forms that
it is known to read wrongly have no tree: see `plain` and `named`. `outcome_item f "…"` adds `f.src`, its tree `f` and `f.parses`.
-/
namespace OutcomeProof
open Bridge

/-- `name = ?e` becomes `name = e`. What a log line shows is not modelled. -/
def debugArgs : List Tok → List Tok
  | .p '=' ' ' :: .p '?' ' ' :: r => .p '=' ' ' :: debugArgs r
  | t :: r => t :: debugArgs r
  | [] => []

def step (self : Mode → P Rs) (m : Mode) : P Rs := fun ts => match m, ts with
  | .unary _, .id "warn" :: .p '!' ' ' :: .p '(' ' ' :: r =>
    (do let es ← ServerProof.logArgs self 100; return Rs.call (.var "tracing::warn!") es) r
  | .binr l p ns, .p '|' ' ' :: .p '=' ' ' :: r =>
    if 1 < p then .ok l ts else (do let b ← self (.expr 1 ns); return Rs.opAssign "|" l b) r
  | m, ts => PathProof.step self m ts

def parse : Nat → Mode → P Rs
  | 0 => fun _ => .err
  | n+1 => step (parse n)

/-- Whether a condition binds names. -/
def binds : Rs → Bool
  | .letc _ _ => true
  | .and a b | .or a b => binds a || binds b
  | .not a => binds a
  | _ => false

/-- **What `eval` may be asked to read.** After a condition that binds names comes no `else`, which could read them. A closure
(`inside`) and an `async` block change nothing by assignment, by `for`, through `&mut` or with `update`. The guard of an arm
binds no names, because its arm would not see them. -/
def plain (inside : Bool) : Rs → Bool
  | .ite c t e => (!binds c || e == .tup .nil) && plain inside c && plain inside t && plain inside e
  | .assign a b | .opAssign _ a b => !inside && plain inside a && plain inside b
  | .forE a b c => !inside && plain inside a && plain inside b && plain inside c
  | .addrMut a => !inside && plain inside a
  | .clos a b => plain true a && plain true b
  | .call f as => plain (inside || f == .var "async block") f && plain (inside || f == .var "async block") as
  | .mcall r m ts as => !(inside && (m == "iter_mut" || m == "remove" || m == "insert" || m == "update")) && plain inside r && plain inside ts && plain inside as
  | .bin _ a b | .and a b | .or a b | .index a b | .cast a b | .letc a b | .mtch a b | .range a b | .rep a b | .alt a b | .cons a b | .param a b
  | .const _ a b | .struct _ a b | .feature _ a b => plain inside a && plain inside b
  | .arm a b c => !binds b && plain inside a && plain inside b && plain inside c
  | .fn _ a b c => plain inside a && plain inside b && plain inside c
  | .letS a b c d => plain inside a && plain inside b && plain inside c && plain inside d
  | .not a | .neg a | .addr a | .deref a | .field a _ | .tryE a | .blk a | .semi a | .ret a | .init _ a | .tup a | .arr a | .ty _ a
  | .structDecl _ a => plain inside a
  | .nil | .int _ _ | .flt _ _ | .str _ | .bool _ | .var _ | .path _ | .brk | .cont | .wild | .bindMut _ => true

/-- **A name for something that is changed through `&mut` never gets a second name.** The evaluator copies values, so a change
through the second name would be lost. `ms` are the parameters of type `&mut T` and the variables of loops over `iter_mut()`.
They may stand before a dot, and as the first argument of `update`, which the evaluator writes back. -/
def named (ms : List String) : Rs → Bool
  | .var x => !ms.contains x
  | .field (.var _) _ => true
  | .mcall r m ts as =>
    (match r with | .var x => !(ms.contains x && (m == "into" || m == "into_iter")) | r => named ms r) && named ms ts &&
    (match m, as with | "update", .cons (.var _) as => named ms as | _, as => named ms as)
  | .forE p it b =>
    let ms' := match p, it with
      | .tup (.cons (.var x) _), .mcall (.mcall _ "iter_mut" _ _) _ _ _ => x :: ms
      | .tup (.cons _ (.cons (.var x) _)), .mcall _ _ _ (.cons (.mcall _ "iter_mut" _ _) _) => x :: ms
      | _, _ => ms
    named ms it && named ms' b
  | .bin _ a b | .and a b | .or a b | .index a b | .mtch a b | .range a b | .rep a b | .alt a b | .cons a b
  | .struct _ a b | .assign a b | .opAssign _ a b | .call a b => named ms a && named ms b
  | .ite a b c => named ms a && named ms b && named ms c
  | .arm _ b c => named ms b && named ms c
  | .letS _ _ c d => named ms c && named ms d
  | .letc _ a | .cast a _ | .clos _ a | .not a | .neg a | .addr a | .addrMut a | .deref a | .field a _ | .tryE a | .blk a | .semi a | .ret a | .init _ a
  | .tup a | .arr a => named ms a
  | _ => true

/-- The parameters of type `&mut T`. `none` if a `&mut` is anywhere else in a type. -/
def mutParams : Rs → Option (List String)
  | .cons (.param p t) r => match p, t with
    | .var x, .addrMut t => if owned t then (mutParams r).map (x :: ·) else none
    | _, t => if owned t then mutParams r else none
  | _ => some []
where
  owned : Rs → Bool
    | .addrMut _ => false
    | .addr a | .ty _ a | .tup a | .arr a => owned a
    | .cons a b | .rep a b => owned a && owned b
    | _ => true

/-- The tree of a function or of a `param!`. An `async fn` is marked in its return type. -/
def tree (ts : List Tok) : Option Rs :=
  let (async, ts) := match skipVis ts with
    | .kw 26 :: r => (true, r)
    | ts => (false, ts)
  match item (parse fuel) (debugArgs ts) with
  | .ok (.fn n ps t b) [] => if plain false b && (mutParams ps).any (named · b) then some (.fn n ps (if async then .ty "async" (.cons t .nil) else t) b) else none
  | .ok (.feature n t e) [] => if async then none else some (.feature n t e)
  | _ => none

/-- Parse one item. `none` if anything is outside the fragment. -/
def parseItem (s : String) : Option Rs :=
  match lex (4 * fuel) false s.toList with
  | none => none
  | some ts => tree ts

open Lean Elab Command Term Meta in
/-- The proof of `f.parses : parseItem f.src = some f` is `rfl`, so the kernel runs the parser. -/
elab "outcome_item " id:ident s:str : command => do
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

end OutcomeProof
