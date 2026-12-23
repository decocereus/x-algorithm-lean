import TopKProof.Syntax
import Bridge.Semantics

/-!
The parser for `page_decode_rerank_scorer.rs` and `page_rl_exploration_scorer.rs`.

**Grammar.** `Bridge.step` with one more statement, `while c { b }`. Its tree is `SelectorProof.whileTree`. Here statements may
follow it. As Rust does, the statement ends at its `}`. A `.` or `?` right after that is refused. An `async fn` is marked in its
return type.

**Rewriting.** `norm` turns five forms that `Bridge.eval` has no meaning for into ones that a context can define. Each has the
meaning that Rust gives to the original.

| Rust | Read as |
| --- | --- |
| `let f = \|..\| b;` and then `f` as an argument | the closure, written where `f` was. `b` has no effect, and no name in it is bound again later |
| `Ok(e)` | a call of a function named `Ok` |
| `r.random::<f64>()` | `r.random_f64()` |
| an argument `r`, where `r: &mut T` is a parameter | `&mut *r`, the reborrow that Rust inserts |
| `&mut rand::rng()` as an argument | `rand::rng()`. The callee has to be linked as one that borrows a temporary: `PageProof.lending` |

If a condition is not met the tree stays as it was, and `eval` is stuck on it.

**Restrictions.** `Bridge.accepts` checks the rewritten tree. It sees both sorts and `select_nth_unstable_by` as `sort_by`, so the
rules for that closure hold. `Bridge.isPure` does not know that some methods write. An item with one of them inside a closure is
refused.
-/
namespace PageProof
open Bridge

def step (self : Mode → P Rs) (m : Mode) : P Rs := fun ts => match m, ts with
  | .stmts, .kw 21 :: r =>
    (do let c ← self (.expr 1 true)
        let b ← self .block
        fun ts => if continues ts then .err ts else
          (do let r ← self .stmts; return Rs.cons (SelectorProof.whileTree c b) r) ts) r
  | m, ts => Bridge.step self m ts

def parse : Nat → Mode → P Rs
  | 0 => fun _ => .err
  | n+1 => step (parse n)

/-! ## Rewriting -/

/-- Methods that write and that `Bridge.isPure` does not know. -/
def writers : List String :=
  ["swap", "sort_unstable", "sort_unstable_by", "select_nth_unstable_by", "truncate", "remove", "random_f64", "random"]

/-- No writer is called inside `e`. -/
def noWriter (e : Rs) : Bool := (gather (fun
  | .mcall _ m _ _ => if writers.contains m then [()] else []
  | _ => []) e).isEmpty

/-- Every variable that is read in `e`. -/
def reads : Rs → List String := gather fun
  | .var x => [x]
  | _ => []

/-- `x` as an argument becomes `v`. -/
def argFor (x : String) (v : Rs) : Rs → Rs
  | .cons h t => .cons (if h == .var x then v else h) (argFor x v t)
  | r => r

def inArgs (x : String) (v : Rs) : Rs → Rs := TopKProof.rewrite fun
  | .call f as => .call f (argFor x v as)
  | .mcall r m ts as => .mcall r m ts (argFor x v as)
  | r => r

/-- `let f = |..| b;` and the rest of its block. -/
def inline : Rs → Rs := TopKProof.rewrite fun
  | .cons (.letS (.var f) .nil (.clos ps b) .nil) r =>
    let later := (binders r).map (·.1)
    if isPure b && noWriter b && !later.contains f && (reads b).all (!later.contains ·) then inArgs f (.clos ps b) r
    else .cons (.letS (.var f) .nil (.clos ps b) .nil) r
  | r => r

def calls : Rs → Rs := TopKProof.rewrite fun
  | .call (.path "Ok") as => .call (.var "Ok") as
  | .mcall r "random" (.cons (.ty "f64" .nil) .nil) .nil => .mcall r "random_f64" .nil .nil
  | .cons (.addrMut (.call (.var "rand::rng") .nil)) r => .cons (.call (.var "rand::rng") .nil) r
  | r => r

/-- `&mut` parameters that no later binding hides. -/
def lent (ps b : Rs) : List String := (namesOf isMutRef ps).filter fun x => !((binders b).map (·.1)).contains x

def norm : Rs → Rs
  | .fn n ps t b => .fn n ps t ((lent ps b).foldl (fun b r => inArgs r (.addrMut (.deref (.var r))) b) (calls (inline b)))
  | r => r

/-! ## The check -/

/-- What `Bridge.accepts` is shown. -/
def shown : Rs → Rs := TopKProof.rewrite fun
  | .mcall r m ts as => .mcall r (if m == "sort_unstable_by" || m == "select_nth_unstable_by" then "sort_by" else m) ts as
  | r => r

/-- No closure calls a writer. -/
def quietClosures (r : Rs) : Bool := (gather (fun
  | .clos _ e => if noWriter e then [] else [()]
  | _ => []) r).isEmpty

/-- The tree of a function. An `async fn` is marked in its return type. -/
def tree (ts : List Tok) : Option Rs :=
  let (async, ts) := match skipVis ts with
    | .kw 26 :: r => (true, r)
    | ts => (false, ts)
  match item (parse fuel) ts with
  | .ok (.fn n ps t b) [] =>
    let r := norm (.fn n ps t b)
    if quietClosures r && accepts (match r with | .fn n ps t b => .fn n ps t (shown b) | r => r) then
      some (.fn n ps (if async then .ty "async" (.cons t .nil) else t) b)
    else none
  | _ => none

/-- Parse one Rust function. `none` if anything is outside the fragment. -/
def parseItem (s : String) : Option Rs :=
  match lex (4 * fuel) false s.toList with
  | none => none
  | some ts => tree ts

open Lean Elab Command Term Meta in
/-- `page_item f "…"` adds `f.src`, its syntax tree `f` and `f.parses : parseItem f.src = some f`.
The proof is `rfl`, so the kernel runs the parser. -/
elab "page_item " id:ident s:str : command => do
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

end PageProof
