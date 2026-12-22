import SelectorProof.Syntax

/-!
`Bridge.parseItem` with what `TopKScoreSelector::select` and the functions around it need.

**Grammar.** Two forms are added to `Bridge.step`.

* `move |x| body` is read as the closure `|x| body`, but only right before a `}`. `Bridge.eval` is stuck on
  a closure that is not an argument, so this gives no program a meaning. `TopKProof.makeClosure` gives one
  to a function whose body ends with a closure.
* `format!("..", x)` is read as a call of `format!`. That is not an identifier, so no program can define it,
  and `Bridge.eval` is stuck on it unless a context says what it is. The template must be a literal in which
  every brace is part of `{}`. Rust reads a variable for `{x}`, which the tree would not show.

**Restrictions.** `Bridge.accepts` checks the whole tree, but sees two kinds of name changed.

* It refuses an unknown method inside the closure of `map`, `filter` or `sort_by`, because the method
  could take `&mut self`. If `x` is a parameter `x: &T`, without `mut`, Rust refuses to call a `&mut self`
  method on it, so `x.m(..)` only borrows. The check sees it as `x.get(..)`. With `mut x: &T` that is not
  so: a method of `&T` itself, such as `Buf::get_u8` of `&[u8]`, can move `x`. Such a call stays refused.
* It refuses a call of a local name, because it reads such a call as that of a function. `let g = f(..);`
  binds what `f` returned, and Rust calls it only if it is a closure or function. `g` is not `mut`, so
  calling it changes nothing it owns. It could still write through a `&mut` that it holds. So the arguments
  of `f` may lend nothing. The check sees `g'(..)`, a function. The evaluator still looks up `g`, which only
  a context can define. See `TopKProof.callClosure`.

Neither rule sees interior mutability, or a `&mut` that `f` got elsewhere, for example by leaking memory. A
context that defines `m` or `g` has to be right about those, as `Bridge` requires for every function.

A name that is bound a second time in the body is not changed, so the check refuses it as before.
`TopKProof/Refused.lean` has programs that each rule keeps out.
-/
namespace TopKProof
open Bridge

/-- Every brace of a format string is part of `{}`. -/
def plainTemplate : List Char → Bool
  | '{' :: '}' :: r => plainTemplate r
  | c :: r => c != '{' && c != '}' && plainTemplate r
  | [] => true

def step (self : Mode → P Rs) (m : Mode) : P Rs := fun ts => match m, ts with
  | .unary ns, .kw 18 :: .p '|' ' ' :: r =>
    (do let ps ← self .patBar
        let b ← self (.expr 1 ns)
        if ← peek (.p '}' ' ') then return Rs.clos ps b
        fail) r
  | .unary _, .id "format" :: .p '!' ' ' :: .p '(' ' ' :: r =>
    (do let as ← self (.exprs ')')
        match as with
        | .cons (.str t) _ =>
          if plainTemplate t.toList then self (.post (.call (.var "format!") as)) else fail
        | _ => fail) r
  | m, ts => Bridge.step self m ts

def parse : Nat → Mode → P Rs
  | 0 => fun _ => .err
  | n+1 => step (parse n)

/-- Rewrite every subterm with `f`, innermost first. -/
def rewrite (f : Rs → Rs) : Rs → Rs
  | .cons a b => f (.cons (rewrite f a) (rewrite f b))
  | .bin o a b => f (.bin o (rewrite f a) (rewrite f b))
  | .and a b => f (.and (rewrite f a) (rewrite f b))
  | .or a b => f (.or (rewrite f a) (rewrite f b))
  | .not a => f (.not (rewrite f a))
  | .neg a => f (.neg (rewrite f a))
  | .addr a => f (.addr (rewrite f a))
  | .addrMut a => f (.addrMut (rewrite f a))
  | .deref a => f (.deref (rewrite f a))
  | .field a x => f (.field (rewrite f a) x)
  | .index a b => f (.index (rewrite f a) (rewrite f b))
  | .call a b => f (.call (rewrite f a) (rewrite f b))
  | .mcall a m t b => f (.mcall (rewrite f a) m t (rewrite f b))
  | .clos p b => f (.clos p (rewrite f b))
  | .cast a t => f (.cast (rewrite f a) t)
  | .tryE a => f (.tryE (rewrite f a))
  | .ite a b c => f (.ite (rewrite f a) (rewrite f b) (rewrite f c))
  | .letc p a => f (.letc p (rewrite f a))
  | .mtch a b => f (.mtch (rewrite f a) (rewrite f b))
  | .arm p a b => f (.arm p (rewrite f a) (rewrite f b))
  | .blk a => f (.blk (rewrite f a))
  | .semi a => f (.semi (rewrite f a))
  | .letS p t a b => f (.letS p t (rewrite f a) (rewrite f b))
  | .forE p a b => f (.forE p (rewrite f a) (rewrite f b))
  | .ret a => f (.ret (rewrite f a))
  | .assign a b => f (.assign (rewrite f a) (rewrite f b))
  | .opAssign o a b => f (.opAssign o (rewrite f a) (rewrite f b))
  | .struct n a b => f (.struct n (rewrite f a) (rewrite f b))
  | .init x a => f (.init x (rewrite f a))
  | .range a b => f (.range (rewrite f a) (rewrite f b))
  | .tup a => f (.tup (rewrite f a))
  | .arr a => f (.arr (rewrite f a))
  | .rep a b => f (.rep (rewrite f a) (rewrite f b))
  | .fn n ps t b => f (.fn n ps t (rewrite f b))
  | r => f r

/-- The type of a shared reference. -/
def isShared : Rs → Bool
  | .addr _ => true
  | _ => false

/-- Parameters `x: &T`. Not `mut x: &T`, and not a name inside a pattern. -/
def sharedParams : Rs → List String
  | .cons (.param (.var x) t) r => if isShared t then x :: sharedParams r else sharedParams r
  | .cons _ r => sharedParams r
  | _ => []

/-- Names bound in the body by `let g = f(..);`, without `mut`, where the arguments lend no `&mut`. -/
def madeByCall (b : Rs) : List String := gather (fun
  | .letS (.var g) .nil (.call (.var _) as) .nil => if quiet as then [g] else []
  | _ => []) b

/-- What `Bridge.accepts` is shown. -/
def shown : Rs → Rs
  | .fn n ps t b =>
    let bound := (binders b).map (·.1)
    let params := namesOf (fun _ => true) ps
    let refs := (sharedParams ps).filter (!bound.contains ·)
    let funs := (madeByCall b).filter fun g => (bound.filter (· == g)).length == 1 && !params.contains g
    .fn n ps t (rewrite (fun
      | .mcall (.var x) m ts as => .mcall (.var x) (if refs.contains x && !libName m then "get" else m) ts as
      | .call (.var g) as => .call (.var (if funs.contains g then g ++ "'" else g)) as
      | r => r) b)
  | r => r

/-- Parse one Rust function. `none` if anything is outside the fragment. -/
def parseItem (s : String) : Option Rs :=
  match lex (4 * fuel) false s.toList with
  | none => none
  | some ts => match item (parse fuel) ts with
    | .ok r [] => if SelectorProof.quietClosures r && accepts (shown r) then some r else none
    | _ => none

open Lean Elab Command Term Meta in
/-- `topk_item f "…"` adds `f.src`, its syntax tree `f` and `f.parses : parseItem f.src = some f`.
The proof is `rfl`, so the kernel runs the parser. -/
elab "topk_item " id:ident s:str : command => do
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

end TopKProof
