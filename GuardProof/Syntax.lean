import Bridge.Syntax
import Lean

/-!
The parser of `Bridge/Syntax.lean` with the Rust that the rule guards need on top of it. The lexer
and the syntax trees are Bridge's. Every case below is new, and everything else goes to `Bridge.step`.

* `|`, `^`, `&`, `<<` and `>>` between operands, and `|=`. `binOp` lists all binary operators in the
  order of precedence of the Rust reference.
* `x @ p` in a pattern. The lexer has no `@`, so it is read as `?`, which no Rust pattern contains.
* Struct patterns, `matches!` with a guard, `fn(A) -> B` as a type, constants inside a function, and
  the macros `all!` and `any!` of `rule_spec/rule.rs`, expanded as that file defines them.
* `#[cfg(test)]` removes the arm, field, variant or statement after it, and `#[cfg(not(test))]` keeps
  it. The trees are those of a build without tests. A removed piece must be one that the parser reads as
  one piece, see `unremovable`. `debug_assert!(..);` is removed. A release build
  does not run it.
* `use A as B;` at the start of a function is applied to the paths of that function. It is refused
  anywhere else.
* `e?.f.m()` as a whole body becomes `let q = e?; q.f.m()`.
* `e.unwrap_or_default()` as a whole body of a function that returns `T` becomes `e.unwrap_or(T::default())`,
  see `typedDefault`.

`faithful` refuses what `GuardProof/Semantics.lean` would run and get wrong: a write inside an expression, a
closure whose name also means something else where it is not called, and a literal of a narrow integer type. That evaluator is stuck
on everything it does not know.
-/
namespace GuardProof
open Bridge (Rs Tok Mode P PR fail eat ident opt peek pathTail mkPath isUpper lex fuel skipVis peekEnd
  mkBin)

/-! ## Tokens -/

/-- `@` becomes `?`. A text with a string or a `?` of its own beside an `@` is refused. -/
def unAt (cs : List Char) : Option (List Char) :=
  if cs.contains '@' then
    if cs.contains '"' || cs.contains '?' then none
    else some (cs.map fun c => if c = '@' then '?' else c)
  else some cs

/-- `use A as B;` at the start of a body: the pairs `(B, A)`, and the tokens after them. -/
def takeUses : List Tok → List (String × String) × List Tok
  | .id "use" :: .id a :: .kw 12 :: .id b :: .p ';' ' ' :: r =>
    let (us, r) := takeUses r; ((b, a) :: us, r)
  | ts => ([], ts)

/-- Apply the aliases to `B::…`. `inside` says that a `::` stands in front, so that the name is not the
first of its path. An alias that is not the start of a path is refused. -/
def rename (us : List (String × String)) (inside : Bool) : List Tok → Option (List Tok)
  | .id x :: r => match us.lookup x, inside, r with
    | none, _, r | some _, true, r => (rename us false r).map (.id x :: ·)
    | some a, false, .p ':' ':' :: r => (rename us true r).map ([.id a, .p ':' ':'] ++ ·)
    | some _, false, _ => none
  | .p ':' ':' :: r => (rename us true r).map (.p ':' ':' :: ·)
  | t :: r => (rename us false r).map (t :: ·)
  | [] => some []

/-- The tokens up to the first `{` and with it, and those after it. -/
def openBody : List Tok → List Tok × List Tok
  | .p '{' ' ' :: r => ([.p '{' ' '], r)
  | t :: r => let (a, b) := openBody r; (t :: a, b)
  | [] => ([], [])

def prepare (ts : List Tok) : Option (List Tok) :=
  let (a, b) := openBody ts
  let (us, r) := takeUses b
  if a.contains (.id "use") || r.contains (.id "use") || !(us.map (·.1)).Nodup then none
  else if us.isEmpty then some ts
  else (rename us false r).map (a ++ ·)

/-- `#[cfg(test)]` is `some true`, `#[cfg(not(test))]` is `some false`. -/
def cfg : List Tok → Option (Bool × List Tok)
  | .p '#' ' ' :: .p '[' ' ' :: .id "cfg" :: .p '(' ' ' :: .id "test" :: .p ')' ' ' ::
      .p ']' ' ' :: r => some (true, r)
  | .p '#' ' ' :: .p '[' ' ' :: .id "cfg" :: .p '(' ' ' :: .id "not" :: .p '(' ' ' ::
      .id "test" :: .p ')' ' ' :: .p ')' ' ' :: .p ']' ' ' :: r => some (false, r)
  | _ => none

/-- What `#[cfg(test)]` cannot remove here: another attribute, which would be taken for the piece, an empty
statement, a `debug_assert!`, which is gone already, and nothing at all. -/
def unremovable : List Tok → Bool
  | .p '#' _ :: _ | .p ';' _ :: _ | .p '}' _ :: _ | .id "debug_assert" :: _ | [] => true
  | _ => false

/-! ## Macros of `rule_spec/rule.rs` -/

/-- `conds!`: `e.leaf()` for an operand and `RuleCond::Not(&e.leaf())` for a negated one. -/
def conds : Rs → Rs
  | .cons (.not e) t =>
    .cons (.call (.path "RuleCond::Not") (.cons (.addr (.mcall e "leaf" .nil .nil)) .nil)) (conds t)
  | .cons e t => .cons (.mcall e "leaf" .nil .nil) (conds t)
  | r => r
def group (con : String) (es : Rs) : Rs :=
  match es with
  | .arr es => .call (.path con) (.cons (.addr (.arr (conds es))) .nil)
  | _ => .wild

/-! ## Grammar -/

/-- A binary operator, its precedence and the tokens after it. Higher binds tighter. Assignment is 1,
ranges 2 and `as` 12. -/
def binOp : List Tok → Option (String × Nat × List Tok)
  | .p '|' '|' :: r => some ("||", 3, r)
  | .p '&' '&' :: r => some ("&&", 4, r)
  | .p '=' '=' :: r => some ("==", 5, r)
  | .p '!' '=' :: r => some ("!=", 5, r)
  | .p '<' '=' :: r => some ("<=", 5, r)
  | .p '>' '=' :: r => some (">=", 5, r)
  | .p '<' ' ' :: .p '<' ' ' :: r => some ("<<", 9, r)
  | .p '>' ' ' :: .p '>' ' ' :: r => some (">>", 9, r)
  | .p '<' ' ' :: r => some ("<", 5, r)
  | .p '>' ' ' :: r => some (">", 5, r)
  | .p '|' ' ' :: .p '=' ' ' :: _ => none
  | .p '|' ' ' :: r => some ("|", 6, r)
  | .p '^' ' ' :: r => some ("^", 7, r)
  | .p '&' ' ' :: r => some ("&", 8, r)
  | .p '+' ' ' :: r => some ("+", 10, r)
  | .p '-' ' ' :: r => some ("-", 10, r)
  | .p '*' ' ' :: r => some ("*", 11, r)
  | .p '/' ' ' :: r => some ("/", 11, r)
  | .p '%' ' ' :: r => some ("%", 11, r)
  | _ => none

/-- Fields of a struct pattern. `..` is `.init ".." .wild`. -/
def fieldPats (self : Mode → P Rs) : Nat → P Rs
  | 0 => fail
  | n+1 => do
    if ← opt (.p '}' ' ') then return Rs.nil
    if ← opt (.p '.' '.') then eat (.p '}' ' '); return Rs.cons (.init ".." .wild) .nil
    let f ← ident
    let p ← (do if ← opt (.p ':' ' ') then self .pat else return Rs.var f)
    if ← opt (.p ',' ' ') then let r ← fieldPats self n; return Rs.cons (.init f p) r
    eat (.p '}' ' ')
    return Rs.cons (.init f p) .nil

/-- Everything after the first element. -/
def tailR : Rs → Rs
  | .cons _ t => t
  | _ => .nil

/-- Skip to the bracket that closes the open one. -/
def skipBraces : Nat → List Tok → PR Unit
  | _, [] => .err []
  | d, t :: r =>
    if t = .p '{' ' ' then skipBraces (d+1) r
    else if t = .p '}' ' ' then (match d with | 0 => .ok () r | d+1 => skipBraces d r)
    else skipBraces d r
/-- Skip to the bracket that closes the open one. -/
def skipParens : Nat → List Tok → PR Unit
  | _, [] => .err []
  | d, t :: r =>
    if t = .p '(' ' ' then skipParens (d+1) r
    else if t = .p ')' ' ' then (match d with | 0 => .ok () r | d+1 => skipParens d r)
    else skipParens d r

def step (self : Mode → P Rs) (m : Mode) : P Rs := fun ts => match m, ts with
  | .binr l p ns, ts => match binOp ts with
    | some (op, q, r) =>
      if q < p then .ok l ts else
        (do let b ← self (.expr (q+1) ns); self (.binr (mkBin op q l b) p ns)) r
    | none => match ts with
      | .p '|' ' ' :: .p '=' ' ' :: r => if 1 < p then .ok l ts else
        (do let b ← self (.expr 1 ns); return Rs.opAssign "|" l b) r
      | .kw 12 :: r => if 12 < p then .ok l ts else
        (do let t ← self .ty; self (.binr (.cast l t) p ns)) r
      | .p '=' ' ' :: r => if 1 < p then .ok l ts else
        (do let b ← self (.expr 1 ns); return Rs.assign l b) r
      | .p _ '=' :: _ | .p '.' '.' :: _ => .err ts
      | ts => .ok l ts
  | .unary ns, .id x :: .p '!' ' ' :: .p '[' ' ' :: r =>
    if x = "all" then (do let es ← self (.exprs ']'); return group "RuleCond::All" es) r
    else if x = "any" then (do let es ← self (.exprs ']'); return group "RuleCond::Any" es) r
    else Bridge.step self (.unary ns) ts
  | .unary _, .id "matches" :: .p '!' ' ' :: .p '(' ' ' :: r =>
    (do let e ← self (.expr 1 false); eat (.p ',' ' ')
        let p ← self .pat
        let g ← (do if ← opt (.kw 3) then self (.expr 1 false) else return Rs.nil)
        let _ ← opt (.p ',' ' '); eat (.p ')' ' ')
        return Rs.mtch e (.cons (.arm p g (.bool true)) (.cons (.arm .wild .nil (.bool false)) .nil))) r
  | .ty, .kw 11 :: .p '(' ' ' :: r =>
    (do let ts ← self (.tys ')')
        let t ← (do if ← opt (.p '-' '>') then self .ty else return Rs.tup .nil)
        return Rs.ty "fn" (.cons (.tup ts) (.cons t .nil))) r
  | .patAlt .nil, .id x :: .p '?' ' ' :: r =>
    (do let p ← self (.patAlt .nil); return Rs.bin "@" (.var x) p) r
  | .patAlt .nil, .id x :: r =>
    if x = "_" then .ok .wild r else
      (do let p ← pathTail 8 none x
          if isUpper p.2 then
            if ← opt (.p '{' ' ') then
              let fs ← fieldPats self 32
              return Rs.struct p.1 fs .nil
          if ← opt (.p '(' ' ') then
            let ps ← self (.pats ')')
            return Rs.call (mkPath p) ps
          return mkPath p) r
  | .arms, ts => match cfg ts with
    | some (true, r) => if unremovable r then .err ts else (do let as ← self .arms; return tailR as) r
    | some (false, _) => .err ts
    | none => Bridge.step self .arms ts
  | .inits name acc, ts => match cfg ts with
    | some (true, r) =>
      (do let _ ← ident
          if ← opt (.p ':' ' ') then let _ ← self (.expr 1 false)
          let _ ← opt (.p ',' ' ')
          self (.inits name acc)) r
    | some (false, _) => .err ts
    | none => Bridge.step self (.inits name acc) ts
  | .stmts, ts => match cfg ts with
    | some (true, .p '{' ' ' :: r) => (do skipBraces 0; self .stmts) r
    | some (true, r) => if unremovable r then .err ts else (do let ss ← self .stmts; return tailR ss) r
    | some (false, r) => self .stmts r
    | none => match ts with
      | .id "debug_assert" :: .p '!' ' ' :: .p '(' ' ' :: r =>
        (do skipParens 0; eat (.p ';' ' '); self .stmts) r
      | .kw 14 :: .id x :: r =>
        (do eat (.p ':' ' '); let t ← self .ty; eat (.p '=' ' ')
            let e ← self (.expr 1 false); eat (.p ';' ' ')
            let r ← self .stmts
            return Rs.cons (.letS (.var x) (.ty "const" (.cons t .nil)) e .nil) r) r
      | ts => Bridge.step self .stmts ts
  | m, ts => Bridge.step self m ts

def parse : Nat → Mode → P Rs
  | 0 => fun _ => .err
  | n+1 => step (parse n)

/-- Variants of an `enum`, without those behind `#[cfg(test)]`. `#[default]` is the only other
attribute. The data of a variant is not kept. -/
def variants (self : Mode → P Rs) : Nat → P Rs
  | 0 => fail
  | n+1 => fun ts => match cfg ts with
    | some (true, r) => if unremovable r then .err ts else (do let vs ← variants self n; return tailR vs) r
    | some (false, _) => .err ts
    | none => match ts with
      | .p '}' ' ' :: r => .ok .nil r
      | .p '#' ' ' :: .p '[' ' ' :: .id "default" :: .p ']' ' ' :: r => variants self n r
      | ts =>
        (do let v ← ident
            if ← opt (.p '(' ' ') then let _ ← self (.tys ')')
            else if ← opt (.p '{' ' ') then let _ ← self .fields
            if ← opt (.p ',' ' ') then
              let r ← variants self n; return Rs.cons (.path v) r
            eat (.p '}' ' '); return Rs.cons (.path v) .nil) ts

def item (self : Mode → P Rs) : P Rs := fun ts => match ts with
  | .kw 14 :: .kw 11 :: r => Bridge.item self (.kw 11 :: r)
  | .kw 14 :: .id _ :: _ | .kw 11 :: _ => Bridge.item self ts
  | .id "enum" :: .id name :: .p '{' ' ' :: r =>
    (do let vs ← variants self 200; return Rs.structDecl ("enum " ++ name) vs) r
  | _ => .err ts

/-! ## `?` -/

/-- `e?` at the start of a chain of methods and fields: `e`, and the chain from `?`. -/
def spine : Rs → Option (Rs × Rs)
  | .tryE e => some (e, .var "?")
  | .mcall r m t as => (spine r).map fun (e, r) => (e, .mcall r m t as)
  | .field r f => (spine r).map fun (e, r) => (e, .field r f)
  | _ => none

def hoist (b : Rs) : Rs :=
  match b with
  | .blk (.cons e .nil) => match spine e with
    | some (e, r) => .blk (.cons (.letS (.var "?") .nil (.tryE e) .nil) (.cons r .nil))
    | none => b
  | _ => b

/-- `hoist` in the body of every closure. -/
def hoistAll : Rs → Rs
  | .clos ps b => .clos ps (hoist (hoistAll b))
  | .cons a b => .cons (hoistAll a) (hoistAll b)
  | .bin o a b => .bin o (hoistAll a) (hoistAll b)
  | .and a b => .and (hoistAll a) (hoistAll b)
  | .or a b => .or (hoistAll a) (hoistAll b)
  | .not a => .not (hoistAll a)
  | .addr a => .addr (hoistAll a)
  | .deref a => .deref (hoistAll a)
  | .field a f => .field (hoistAll a) f
  | .call a b => .call a (hoistAll b)
  | .mcall a m t b => .mcall (hoistAll a) m t (hoistAll b)
  | .ite a b c => .ite (hoistAll a) (hoistAll b) (hoistAll c)
  | .letc p e => .letc p (hoistAll e)
  | .mtch e as => .mtch (hoistAll e) (hoistAll as)
  | .arm p g b => .arm p (hoistAll g) (hoistAll b)
  | .blk b => .blk (hoistAll b)
  | .semi b => .semi (hoistAll b)
  | .letS p t e x => .letS p t (hoistAll e) x
  | .init f e => .init f (hoistAll e)
  | .struct n a b => .struct n (hoistAll a) (hoistAll b)
  | .fn n p t b => .fn n p t (hoist (hoistAll b))
  | r => r

/-! ## What the evaluator would misread

It threads writes through statements only, so a write anywhere else would be lost. `?` leaves the
function or closure around it, which the evaluator does for `let p = e?;` only. -/

/-- Methods with one `&mut` parameter that the evaluator supports. -/
def outNames : List String := ["leaves"]

/-- `st`: the expression is a statement, or the last one of a block in that position. -/
def placed (st : Bool) : Rs → Bool
  | .cons a b => placed st a && placed st b
  | .blk a | .semi a => placed st a
  | .ite c t e => placed false c && placed st t && placed st e
  | .mtch e as => placed false e && placed st as
  | .arm _ g b => placed false g && placed st b
  | .forE _ i b => st && placed false i && placed st b
  | .letS _ _ (.tryE e) .nil => placed false e
  | .letS _ _ e .nil => placed false e
  | .opAssign _ (.var _) e | .assign (.var _) e => st && placed false e
  | .ret e => st && placed false e
  | .mcall r m _ as =>
    if m = "push" then st && Bridge.isBinder r && placed false as
    else if outNames.contains m then st && placed false r && match as with
      | .cons (.addrMut (.var _)) .nil | .cons (.var _) .nil => true
      | _ => false
    else placed false r && placed false as
  | .bin _ a b | .and a b | .or a b | .call a b | .struct _ a b | .index a b => placed false a && placed false b
  | .clos _ b => placed false b
  | .not a | .addr a | .deref a | .field a _ | .init _ a | .tup a | .arr a | .cast a _ | .letc _ a =>
    placed false a
  | .nil | .int .. | .str _ | .bool _ | .var _ | .path _ => true
  | _ => false

def count (p : Rs → Bool) (e : Rs) : Nat := (Bridge.gather (fun e => if p e then [()] else []) e).length

/-- The variables that a pattern binds. -/
def bound (p : Rs) : List String := Bridge.gather (fun | .var x | .bindMut x => [x] | _ => []) p

/-- The evaluator keeps a closure bound by `let` apart from the variables. A call looks for a closure first,
and a plain name only for a variable. So in `cs`, the names that mean such a closure here, a name may only be
called, and in `hs`, those of closures that a variable hides here, it may not be called. -/
def closuresApart (cs hs : List String) : Rs → Bool
  | .var x => !cs.contains x
  | .call (.var f) as => !hs.contains f && closuresApart cs hs as
  | .cons (.letS (.var f) _ (.clos ps b) .nil) t =>
    closuresApart (cs.filter (!(bound ps).contains ·)) (hs ++ cs.filter (bound ps).contains) b &&
    closuresApart (f :: cs) (hs.filter (· != f)) t
  | .cons (.letS p _ i .nil) t => closuresApart cs hs i &&
    closuresApart (cs.filter (!(bound p).contains ·)) (hs ++ cs.filter (bound p).contains) t
  | .clos p b => closuresApart (cs.filter (!(bound p).contains ·)) (hs ++ cs.filter (bound p).contains) b
  | .arm p g b =>
    closuresApart (cs.filter (!(bound p).contains ·)) (hs ++ cs.filter (bound p).contains) g &&
    closuresApart (cs.filter (!(bound p).contains ·)) (hs ++ cs.filter (bound p).contains) b
  | .forE p i b => closuresApart cs hs i &&
    closuresApart (cs.filter (!(bound p).contains ·)) (hs ++ cs.filter (bound p).contains) b
  -- the scope of these names is not followed
  | .letc p e => closuresApart cs hs e && (bound p).all fun x => !cs.contains x && !hs.contains x
  | .cons a b | .bin _ a b | .and a b | .or a b | .index a b | .call a b | .mtch a b | .struct _ a b | .assign a b
  | .opAssign _ a b | .mcall a _ _ b => closuresApart cs hs a && closuresApart cs hs b
  | .ite a b c => closuresApart cs hs a && closuresApart cs hs b && closuresApart cs hs c
  | .not a | .addr a | .addrMut a | .deref a | .field a _ | .cast a _ | .tryE a | .blk a | .semi a | .ret a | .init _ a
  | .tup a | .arr a => closuresApart cs hs a
  | .nil | .int .. | .str _ | .bool _ | .path _ => true
  | _ => false

/-- Literals of a narrow type would need the bounds of that type. -/
def wide (e : Rs) : Bool :=
  count (fun | .int _ s => s != "" && s != "u64" && s != "usize" | _ => false) e == 0

def faithful : Rs → Bool
  | .fn _ _ _ b => placed true b && closuresApart [] [] b && wide b
  | .const _ _ e => placed false e && wide e
  | .structDecl .. => true
  | _ => false

/-- Parse one Rust item. `none` if anything is outside the fragment. -/
def parseItem (s : String) : Option Rs := do
  let cs ← unAt s.toList
  let ts ← lex (4 * fuel) false cs
  let ts ← prepare ts
  match item (parse fuel) ts with
  | .ok r [] => let r := hoistAll r; if faithful r then some r else none
  | _ => none

/-! ## `Self` -/

/-- `Self` and `Self::x` in `impl me`. -/
def selfTo (me p : String) : String :=
  match p.toList with
  | 'S' :: 'e' :: 'l' :: 'f' :: r => match r with
    | [] => me
    | ':' :: _ => me ++ String.ofList r
    | _ => p
  | _ => p

/-- A body that is just `e.unwrap_or_default()`, in a function that returns `T`, is
`e.unwrap_or(T::default())`. Elsewhere the type of the default is not known, and the evaluator is stuck on
an absent value. -/
def typedDefault (me : String) (t b : Rs) : Rs :=
  match t, b with
  | .ty t .nil, .blk (.cons (.mcall e "unwrap_or_default" .nil .nil) .nil) =>
    .blk (.cons (.mcall e "unwrap_or" .nil (.cons (.call (.var (selfTo me t ++ "::default")) .nil) .nil)) .nil)
  | _, b => b

/-- The item with `Self` replaced by the type of the `impl` it stands in. Types are not used by the
evaluator, apart from those of constants, and are left alone. -/
def inImpl (me : String) : Rs → Rs
  | .path p => .path (selfTo me p)
  | .var p => .var (selfTo me p)
  | .struct n a b => .struct (selfTo me n) (inImpl me a) (inImpl me b)
  | .cons a b => .cons (inImpl me a) (inImpl me b)
  | .bin o a b => .bin o (inImpl me a) (inImpl me b)
  | .and a b => .and (inImpl me a) (inImpl me b)
  | .index a b => .index (inImpl me a) (inImpl me b)
  | .or a b => .or (inImpl me a) (inImpl me b)
  | .alt a b => .alt (inImpl me a) (inImpl me b)
  | .call a b => .call (inImpl me a) (inImpl me b)
  | .clos a b => .clos (inImpl me a) (inImpl me b)
  | .mtch a b => .mtch (inImpl me a) (inImpl me b)
  | .letc a b => .letc (inImpl me a) (inImpl me b)
  | .opAssign o a b => .opAssign o (inImpl me a) (inImpl me b)
  | .assign a b => .assign (inImpl me a) (inImpl me b)
  | .not a => .not (inImpl me a)
  | .addr a => .addr (inImpl me a)
  | .addrMut a => .addrMut (inImpl me a)
  | .deref a => .deref (inImpl me a)
  | .field a f => .field (inImpl me a) f
  | .tryE a => .tryE (inImpl me a)
  | .blk a => .blk (inImpl me a)
  | .semi a => .semi (inImpl me a)
  | .ret a => .ret (inImpl me a)
  | .init f a => .init f (inImpl me a)
  | .tup a => .tup (inImpl me a)
  | .arr a => .arr (inImpl me a)
  | .cast a t => .cast (inImpl me a) t
  | .mcall a m t b => .mcall (inImpl me a) m t (inImpl me b)
  | .ite a b c => .ite (inImpl me a) (inImpl me b) (inImpl me c)
  | .arm a b c => .arm (inImpl me a) (inImpl me b) (inImpl me c)
  | .forE a b c => .forE (inImpl me a) (inImpl me b) (inImpl me c)
  | .letS p t e x => .letS (inImpl me p) t (inImpl me e) (inImpl me x)
  | .fn n ps t b => .fn n ps t (typedDefault me t (inImpl me b))
  | .const n t e => .const n t (inImpl me e)
  | r => r

open Lean Elab Command Term Meta in
/-- `guard_item f "Impl" "…"` adds

* `f.src`, the text, `f`, its tree, and `f.parses : parseItem f.src = some f`,
* `f.code := inImpl "Impl" f` and `f.code_eq : f.code = t` for the explicit tree `t`.

Both proofs are `rfl`, so the kernel runs the parser. -/
elab "guard_item " id:ident me:str s:str : command => do
  let src := s.getString
  let some r := parseItem src | throwError "{id}: outside the Rust fragment"
  let n := (← getCurrNamespace) ++ id.getId
  let rs := Lean.mkConst ``Rs
  liftTermElabM do
    let define (k : Name) (t v : Expr) := addAndCompile <| .defnDecl {
      name := k, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe }
    define (n ++ `src) (Lean.mkConst ``String) (mkStrLit src)
    define n rs (toExpr r)
    enableRealizationsForConst n
    define (n ++ `code) rs (mkApp2 (Lean.mkConst ``inImpl) (mkStrLit me.getString) (Lean.mkConst n))
    let some' := mkApp2 (Lean.mkConst ``Option.some [0]) rs (Lean.mkConst n)
    let opt := mkApp (Lean.mkConst ``Option [0]) rs
    addDecl <| .thmDecl {
      name := n ++ `parses, levelParams := []
      type := mkApp3 (Lean.mkConst ``Eq [1]) opt (mkApp (Lean.mkConst ``parseItem) (Lean.mkConst (n ++ `src))) some'
      value := mkApp2 (Lean.mkConst ``Eq.refl [1]) opt some' }
    let t := toExpr (inImpl me.getString r)
    addDecl <| .thmDecl {
      name := n ++ `code_eq, levelParams := []
      type := mkApp3 (Lean.mkConst ``Eq [1]) rs (Lean.mkConst (n ++ `code)) t
      value := mkApp2 (Lean.mkConst ``Eq.refl [1]) rs t }

end GuardProof
