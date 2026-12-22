import Bridge.Syntax

/-!
The parser for the stage runner in `candidate-pipeline/candidate_pipeline.rs`.

It is `Bridge.step` with three additions. Each new tree uses a name that contains a keyword or a space,
so no other Rust text can produce it.

| Rust | Tree |
| --- | --- |
| `async fn f(..) -> T` | `fn f`, with return type `ty "async" [T]` |
| `async move { b }` | `call (var "async move") (blk b)` |
| `S { f: p, g }` as a pattern | `struct "S"` with one `init` per field, as for an expression |

`e.await` needs no addition. `Bridge.step` reads it as the field `await`, which is a keyword and cannot
name a real field.

`Bridge.accepts` is not used, because it states what `Bridge.eval` cannot handle and that evaluator is
not used here. `StageProof.eval` is stuck on what it does not know. Three things it would get wrong, and
`promptIters` refuses them:

* an iterator that is stored and consumed later, since `eval` runs the closures at once. One whose closure
  only reads its argument is allowed, since nobody can tell when that runs;
* `filter` after `filter`, since Rust alternates between the two closures;
* a closure that changes a variable, since `eval` drops the change.
-/
namespace StageProof
open Bridge

/-- The fields of a struct pattern, after `{`. -/
def patFields (self : Mode → P Rs) : Nat → P Rs
  | 0 => fail
  | n+1 => do
    if ← opt (.p '}' ' ') then return .nil
    let f ← ident
    let p ← (do if ← opt (.p ':' ' ') then self .pat else return Rs.var f)
    if ← opt (.p ',' ' ') then
      let r ← patFields self n
      return .cons (.init f p) r
    eat (.p '}' ' ')
    return .cons (.init f p) .nil

def step (self : Mode → P Rs) (m : Mode) : P Rs := fun ts => match m, ts with
  | .unary _, .kw 26 :: .kw 18 :: r => (do let b ← self .block; return Rs.call (.var "async move") b) r
  | .patAlt .nil, .id s :: .p '{' ' ' :: r =>
    if isUpper s then (do let fs ← patFields self 100; return Rs.struct s fs .nil) r else .err ts
  | m, ts => Bridge.step self m ts

def parse : Nat → Mode → P Rs
  | 0 => fun _ => .err
  | n+1 => step (parse n)

/-- The tree of a whole item. -/
def tree (ts : List Tok) : Option Rs :=
  let (async, ts) := match ts with
    | .kw 26 :: r => (true, r)
    | ts => (false, ts)
  match item (parse fuel) ts with
  | .ok (.fn n ps t b) [] => some (.fn n ps (if async then .ty "async" (.cons t .nil) else t) b)
  | _ => none

/-- An iterator with closures that have not run yet. -/
def isLazy : Rs → Bool
  | .mcall _ m _ (.cons (.clos ..) .nil) => m == "filter" || m == "map"
  | _ => false

/-- Methods that change their receiver. -/
def changes (m : String) : Bool := m == "extend" || m == "split_off" || m == "next" || m == "reserve"

/-- The closure body assigns, borrows mutably or calls a method that changes its receiver. -/
def altersVars (b : Rs) : Bool := !(gather (fun
  | .assign .. | .opAssign .. | .addrMut _ => [()]
  | .mcall _ m _ _ => if changes m then [()] else []
  | _ => []) b).isEmpty

/-- Reads variables and asks whether they are empty. It makes no call that anyone can see. -/
def readsOnly : Rs → Bool
  | .var _ => true
  | .not a => readsOnly a
  | .mcall a m .nil .nil => m == "is_empty" && readsOnly a
  | _ => false

/-- `r.filter(c)` that may be stored: it does not matter when `c` runs. -/
def storable : Rs → Bool
  | .mcall r "filter" .nil (.cons (.clos _ b) .nil) => !isLazy r && readsOnly b
  | _ => false

/-- `let _ = join_all(x).await`. It consumes the iterator `x` before anything else can happen. -/
def joins (x : String) : Rs → Bool
  | .letS _ _ (.field (.call (.var "join_all") (.cons (.var y) .nil)) "await") _ => x == y
  | _ => false

/-- An iterator with closures is consumed by `collect` where it is made, or named and passed to `join_all` by
the next statement, or `storable`. -/
def promptIters : Rs → Bool
  | .cons h t =>
    (match h with
      | .letS (.var x) _ i _ => if isLazy i then (match t with | .cons s _ => joins x s | _ => false) else promptIters i
      | .letS (.bindMut _) _ i _ => (!isLazy i || storable i) && promptIters i
      | h => !isLazy h && promptIters h) && promptIters t
  | .mcall r m _ as => (if isLazy r then (m == "collect" || m == "map") else true) &&
    promptIters r && promptIters as
  | .clos _ b => !isLazy b && !altersVars b && promptIters b
  | .bin _ a b | .and a b | .or a b | .index a b | .call a b | .cast a b | .letc a b | .mtch a b
  | .assign a b | .opAssign _ a b | .struct _ a b | .range a b | .rep a b | .alt a b =>
    !isLazy a && !isLazy b && promptIters a && promptIters b
  | .not a | .neg a | .addr a | .addrMut a | .deref a | .field a _ | .tryE a | .blk a | .semi a
  | .ret a | .init _ a | .tup a | .arr a => !isLazy a && promptIters a
  | .ite a b c | .arm a b c | .forE a b c =>
    !isLazy a && !isLazy b && !isLazy c && promptIters a && promptIters b && promptIters c
  | .letS _ _ i _ => !isLazy i && promptIters i
  | _ => true

/-- Parse one Rust function. `none` if anything is outside the fragment. -/
def parseItem (s : String) : Option Rs :=
  match lex (4 * fuel) false s.toList with
  | none => none
  | some ts => match tree ts with
    | some (.fn n ps t b) => if promptIters b then some (.fn n ps t b) else none
    | _ => none

open Lean Elab Command Term Meta in
/-- `stage_item f "…"` adds `f.src`, its syntax tree `f` and `f.parses : parseItem f.src = some f`.
The proof is `rfl`, so the kernel runs the parser. -/
elab "stage_item " id:ident s:str : command => do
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

end StageProof
