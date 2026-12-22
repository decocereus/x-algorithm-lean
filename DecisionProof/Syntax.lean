import TimelineProof.Syntax

/-!
The parser of `TimelineProof/Syntax.lean` with the Rust that the rule engine needs on top of it.
The syntax trees are Bridge's. Everything not listed here goes to `TimelineProof.step`.

* The tokens `^`, `@` and `|=`, which Bridge's lexer refuses. `lex` is otherwise a copy of it.
* `|`, `^` and `&` between values, with Rust's precedence. `binr` replaces Bridge's.
* `#[cfg(test)]` in front of a statement or a field removes it, and `#[cfg(not(test))]` keeps it.
  So the tree is that of the service, not of its unit tests. Any other attribute is refused.
* `panic!`, `assert!` and `debug_assert!`. The messages are parsed and dropped.
* Patterns `x @ p`, `..` in a tuple, and the type `fn(A, B) -> C`.
* In a block: `use A as B;`, `use A::{X, Y};`, a nested `const` or `const fn`, and `while let`. `eval` is
  stuck on all four. `MustHave.lean` says what they mean.

`parseItem` ends with `faithful`, which refuses what `DecisionProof/Semantics.lean` would run and get
wrong. The evaluator is stuck on what it does not know.
-/
namespace DecisionProof
open Bridge (Rs Tok Mode P PR fail eat ident opt peek fuel skipVis skipTo gather anyOf allOf)

/-! ## Lexer -/

def two (a b : Char) : Bool := Bridge.two a b || (a == '|' && b == '=')
def one (c : Char) : Bool := Bridge.one c || c == '^' || c == '@'

def lex : Nat → Bool → List Char → Option (List Tok)
  | 0, _, _ => none
  | _+1, _, [] => some []
  | n+1, dot, c :: cs =>
    if c == ' ' || c == '\n' || c == '\t' then lex n dot cs
    else if Bridge.isIdStart c then
      let (w, r) := Bridge.spanC Bridge.isIdChar [] (c :: cs)
      let t := match Bridge.kwOf w with | some k => Tok.kw k | none => .id (String.ofList w)
      (lex n false r).map (t :: ·)
    else if c.isDigit then
      match Bridge.lexNum dot (c :: cs) with
      | some (t, r) => (lex n false r).map (t :: ·)
      | none => none
    else if c == '"' then
      let (w, r) := Bridge.spanC (fun c => c != '"' && c != '\\') [] cs
      match r with
      | '"' :: r => (lex n false r).map (.str (String.ofList w) :: ·)
      | _ => none
    else if c == '\'' then
      -- Lifetimes are dropped. Character literals are outside the fragment.
      let (w, r) := Bridge.spanC Bridge.isIdChar [] cs
      match w, r with
      | [], _ => none
      | _, '\'' :: _ => none
      | _, _ => lex n false r
    else match c, cs with
      | '/', '/' :: _ => none
      | '/', '*' :: _ => none
      | '.', '.' :: '=' :: _ => none
      | c, d :: r =>
        if two c d then (lex n false r).map (.p c d :: ·)
        else if one c then (lex n (c == '.') (d :: r)).map (.p c ' ' :: ·)
        else none
      | c, [] => if one c then some [.p c ' '] else none

/-! ## `cfg(test)` -/

/-- What may follow a block that is not the end of its statement, field or arm. -/
def goesOn : List Tok → Bool
  | .p ';' ' ' :: _ | .p ',' ' ' :: _ | .p '.' ' ' :: _ | .kw 4 :: _ => true
  | _ => false

/-- Drop one statement, field or arm: up to `;` or `,` outside brackets, or only `;` for a `let`. `blk`
says that it is a block, which ends at its bracket. `none` if its end is not certain: the enclosing bracket
closes first, a block ends it without `;` or `,`, or a `|` may start the parameters of a closure. -/
def skipOne : Nat → Bool → Bool → List Tok → Option (List Tok)
  | _, _, _, [] => none
  | d, blk, lets, t :: r =>
    if t = .p '(' ' ' ∨ t = .p '[' ' ' ∨ t = .p '{' ' ' then skipOne (d+1) blk lets r
    else if t = .p ')' ' ' ∨ t = .p ']' ' ' ∨ t = .p '}' ' ' then match d with
      | 0 => none
      | 1 => if t = .p '}' ' ' then (if blk then some r else if goesOn r then skipOne 0 blk lets r else none)
        else skipOne 0 blk lets r
      | d+2 => skipOne (d+1) blk lets r
    else if d = 0 ∧ t = .p '|' ' ' then none
    else if d = 0 ∧ (t = .p ';' ' ' ∨ t = .p ',' ' ' ∧ !lets) then some r
    else skipOne d blk lets r

/-- The tokens of the build without `cfg(test)`. -/
def production : Nat → List Tok → Option (List Tok)
  | 0, _ => none
  | _+1, [] => some []
  | n+1, .p '#' ' ' :: .p '[' ' ' :: .id "cfg" :: .p '(' ' ' :: .id "test" :: .p ')' ' ' :: .p ']' ' ' :: r =>
    (skipOne 0 (r.head? == some (.p '{' ' ')) (r.head? == some (.kw 1)) r).bind (production n)
  | n+1, .p '#' ' ' :: .p '[' ' ' :: .id "cfg" :: .p '(' ' ' :: .id "not" :: .p '(' ' ' :: .id "test" ::
      .p ')' ' ' :: .p ')' ' ' :: .p ']' ' ' :: r => production n r
  | _+1, .p '#' ' ' :: _ => none
  | n+1, t :: r => (production n r).map (t :: ·)

/-! ## Parser -/

/-- Rust's precedence. `=`, `|=` and ranges are below, `as` is above. -/
def binOp : Tok → Option (String × Nat)
  | .p '|' '|' => some ("||", 3)
  | .p '&' '&' => some ("&&", 4)
  | .p '=' '=' => some ("==", 5)
  | .p '!' '=' => some ("!=", 5)
  | .p '|' ' ' => some ("|", 6)
  | .p '^' ' ' => some ("^", 7)
  | .p '&' ' ' => some ("&", 8)
  | _ => none

/-- Arithmetic and order comparisons do not occur in the engine and are refused. -/
def refused : Tok → Bool
  | .p '<' _ | .p '>' _ | .p '+' _ | .p '-' _ | .p '*' _ | .p '/' _ | .p '%' _ | .p '.' '.' | .kw 12 => true
  | _ => false

def panicCall : Rs := .call (.var "panic!") .nil

/-- The first argument of a macro call, or `nil`. -/
def firstArg : Rs → Rs
  | .cons h _ => h
  | _ => .nil

def step (self : Mode → P Rs) (m : Mode) : P Rs := fun ts => match m, ts with
  | .binr l _ _, [] => .ok l []
  | .binr l p ns, t :: r =>
    match binOp t with
    | some (op, q) =>
      if q < p then .ok l (t :: r) else
        (do let b ← self (.expr (q+1) ns)
            self (.binr (Bridge.mkBin op q l b) p ns)) r
    | none =>
      if refused t then .err (t :: r)
      else if t = .p '|' '=' then
        if 1 < p then .ok l (t :: r) else (do let b ← self (.expr 1 ns); return Rs.opAssign "|" l b) r
      else if t = .p '=' ' ' then
        if 1 < p then .ok l (t :: r) else (do let b ← self (.expr 1 ns); return Rs.assign l b) r
      else .ok l (t :: r)
  | .unary _, .id x :: .p '!' ' ' :: .p '(' ' ' :: r =>
    if x = "panic" then (do let _ ← self (.exprs ')'); return panicCall) r
    else if x = "assert" then
      (do let as ← self (.exprs ')'); return Rs.ite (.not (firstArg as)) panicCall (.tup .nil)) r
    else if x = "debug_assert" then
      (do let as ← self (.exprs ')'); return Rs.ite (.not (firstArg as)) (.call (.var "debug_panic!") .nil) (.tup .nil)) r
    else if x = "matches" then TimelineProof.step self m ts
    else .err ts
  | .unary _, .id x :: .p '!' ' ' :: .p '[' ' ' :: r =>
    if x = "all" ∨ x = "any" then TimelineProof.step self m ts else .err (.id x :: r)
  | .ty, .kw 11 :: .p '(' ' ' :: r =>
    (do let ts ← self (.tys ')'); eat (.p '-' '>'); let t ← self .ty
        return Rs.ty "fn" (.cons (.tup ts) (.cons t .nil))) r
  | .stmts, .id "use" :: .id a :: .kw 12 :: .id b :: .p ';' ' ' :: r =>
    (do let t ← self .stmts; return Rs.cons (.init "use" (.init b (.path a))) t) r
  | .stmts, .id "use" :: .id a :: .p ':' ':' :: .p '{' ' ' :: r =>
    (do let ps ← self (.pats '}'); eat (.p ';' ' '); let t ← self .stmts
        return Rs.cons (.init "use" (.init a (.tup ps))) t) r
  | .stmts, .kw 14 :: r =>
    (do let i ← TimelineProof.item self; let t ← self .stmts; return Rs.cons i t) (.kw 14 :: r)
  | .stmts, .kw 21 :: .kw 1 :: r =>
    (do let p ← self .pat; eat (.p '=' ' '); let e ← self (.expr 1 true); let b ← self .block
        let t ← self .stmts; return Rs.cons (.init "while" (.ite (.letc p e) b .nil)) t) r
  | .patAlt .nil, .p '.' '.' :: r => .ok (.init ".." .wild) r
  | .patAlt .nil, .id x :: .p '@' ' ' :: r => (do let p ← self (.patAlt .nil); return Rs.init x p) r
  | m, ts => TimelineProof.step self m ts

def parse : Nat → Mode → P Rs
  | 0 => fun _ => .err
  | n+1 => step (parse n)

def item (self : Mode → P Rs) : P Rs := TimelineProof.item self

/-! ## What the evaluator would misread

**Copies of a `&mut`.** The evaluator holds a `&mut` parameter by value and writes it back when the
call returns, so a second name for it would lose writes. `lendsOnly` allows such a parameter only where
Rust borrows it again: as the base of a field, as a receiver, under `*`, or as an argument of a
function. A `&mut` inside another type or in a return type is refused. Any other `&mut e` names the
variable at the root of `e`, and `rootsOnce` asks that nothing else in the function has that name.

**`collect`.** The evaluator builds a list. So the type must be a visible `Vec`: an annotated `let`,
the end of a function that returns a `Vec`, or the argument of `Self::gated`, whose parameters are
`Vec`s.

**Laziness.** The evaluator runs an iterator at once. That differs only for closures that write, and
`Semantics.lean` accepts one of those only as the last closure of `map(..).collect()`. -/

/-- The last expression of a body. -/
def tailOf : Rs → Rs
  | .blk b => tailOf b
  | .cons h .nil => h
  | .cons _ t => tailOf t
  | r => r

def isCollect : Rs → Bool
  | .mcall _ "collect" .nil .nil => true
  | _ => false

def isVec : Rs → Bool
  | .ty "Vec" _ => true
  | _ => false

def count (p : Rs → Bool) (e : Rs) : Nat := (gather (fun e => if p e then [()] else []) e).length

def collectsVecs (ret body : Rs) : Bool :=
  let lets := count (fun | .letS _ t e _ => isVec t && isCollect e | _ => false) body
  let args := count (fun
    | .call (.var "Self::gated") (.cons e .nil) => isCollect e
    | .call (.var "Self::gated") (.cons _ (.cons e .nil)) => isCollect e
    | _ => false) body
  let last := if isVec ret && isCollect (tailOf body) then 1 else 0
  count (fun | .mcall _ "collect" _ _ => true | _ => false) body == lets + args + last

def total (f : Rs → Nat) (e : Rs) : Nat := (gather (fun e => [f e]) e).foldl (· + ·) 0

/-- How often `x` is an element of a list of arguments. -/
def direct (x : String) : Rs → Nat
  | .cons h t => (if h = .var x then 1 else 0) + direct x t
  | _ => 0

/-- Every use of the variable `x` in `e` borrows it again. A pattern that binds `x` counts as a use. -/
def lendsOnly (x : String) (e : Rs) : Bool :=
  total (fun e => match e with | .var y | .bindMut y => if x = y then 1 else 0 | _ => 0) e ==
  total (fun
    | .field a _ | .deref a | .mcall a _ _ _ => if a = .var x then 1 else 0
    | .call (.var _) as => direct x as
    | _ => 0) e

/-- The variables that a pattern binds. -/
def binds (p : Rs) : List String := gather (fun | .var x | .bindMut x => [x] | .init x _ => [x] | _ => []) p
def allBinds (ps e : Rs) : List String :=
  (gather (fun | .cons (.param p _) _ => binds p | _ => []) ps ++
   gather (fun | .letS p _ _ _ | .arm p _ _ | .letc p _ | .forE p _ _ | .clos p _ => binds p | _ => []) e)
/-- The variable that a place starts from. -/
def root : Rs → Option String
  | .var x => some x
  | .field a _ | .deref a => root a
  | _ => none
def rootsOnce (ps e : Rs) : Bool :=
  (gather (fun | .addrMut a => [root a] | _ => []) e).all fun
    | some x => (allBinds ps e).count x ≤ 1
    | none => false

def isParam : Rs → Bool
  | .param _ t => !Bridge.nestsMutRef (match t with | .addrMut t => t | t => t)
  | _ => true

/-- The items declared inside `e`. `gather` does not look into them. -/
def nested (e : Rs) : List Rs := gather (fun | .fn n ps t b => [.fn n ps t b] | .const n t b => [.const n t b] | _ => []) e
def bodyOf : Rs → Rs
  | .fn _ _ _ b | .const _ _ b => b
  | _ => .nil

/-- One item, apart from those inside it. -/
def faithfulTo : Rs → Bool
  | .fn _ ps t b => allOf isParam ps && allOf (fun
      | .param (.var x) (.addrMut _) => lendsOnly x b
      | .param _ (.addrMut _) => false
      | _ => true) ps && rootsOnce ps b && !Bridge.hasMutRef t && collectsVecs t b
  | .const _ _ e => rootsOnce .nil e && collectsVecs .nil e
  | .structDecl .. => true
  | _ => false
def faithful (r : Rs) : Bool :=
  faithfulTo r && (nested (bodyOf r)).all fun i => faithfulTo i && (nested (bodyOf i)).isEmpty

/-- Parse one Rust item. `none` if anything is outside the fragment. -/
def parseItem (s : String) : Option Rs :=
  match (lex (4 * fuel) false s.toList).bind (production fuel) with
  | none => none
  | some ts => match item (parse fuel) ts with
    | .ok r [] => if faithful r then some r else none
    | _ => none

/-- `parseItem`, with a reason when it fails. For error messages only. -/
def why (s : String) : String :=
  match lex (4 * fuel) false s.toList with
  | none => "lexer"
  | some ts => match production fuel ts with
    | none => "cfg"
    | some ts => match item (parse fuel) ts with
      | .ok _ [] => "faithful"
      | .ok _ ts => s!"trailing {repr (ts.take 12)}"
      | .err ts => s!"at {repr (ts.take 12)}"

open Lean Elab Command Term Meta in
/-- `engine_item f "…"` adds `f.src`, its syntax tree `f` and `f.parses : parseItem f.src = some f`.
The proof is `rfl`, so the kernel runs the parser. -/
elab "engine_item " id:ident s:str : command => do
  let src := s.getString
  let some r := parseItem src | throwError "{id}: outside the Rust fragment, {why src}"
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

end DecisionProof
